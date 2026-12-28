#!/usr/bin/env python3
"""The timing battery of ADR 0104: which instructions take the same time
whatever they work on.

  battery.py --write <out.c> [--arch x86_64|arm64]
  battery.py --run <out.json> [--dit] [--cc clang]

--write makes the C file with one function for each form of an instruction,
which timing.c times. --run compiles both and runs them on this machine, on
one core that should have nothing else to do. A run takes a few minutes.

The forms are what a vendor's list (Intel's DOIT, Arm's DIT) nominates and
LLVM uses for integer code. A list only nominates (Dean, 2026-12-02): what the
check of the object allows is what passed here (table.py keeps it).
"""

import argparse
import os
import platform
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TIMES = 32


class Forms:
    def __init__(self):
        self.rows = []

    def add(self, key, form, body, before="", needs=""):
        """`body` reads the operands a and b, and gives its answer in d."""
        self.rows.append((key, form, needs, before, body))


# What has the same name on 512 bits.
ON_512 = """vpaddb vpaddw vpaddd vpaddq vpsubb vpsubw vpsubd vpsubq vpmullw
    vpmulhw vpmulhuw vpmuludq vpmaddwd vpminub vpmaxub vpminsw vpmaxsw vpaddusb
    vpaddusw vpsubusb vpsubusw vpaddsb vpaddsw vpsubsb vpsubsw vpavgb vpavgw
    vpsadbw vpackuswb vpacksswb vpackssdw vpunpcklbw vpunpcklwd vpunpckldq
    vpunpcklqdq vpunpckhbw vpunpckhwd vpunpckhdq vpunpckhqdq vpshufb vpmulhrsw
    vpmaddubsw vpalignr vpmulld vpmuldq vpminud vpmaxud vpminuw vpmaxuw vpminsd
    vpmaxsd vpminsb vpmaxsb vpackusdw vandps vorps vxorps vandnps vandpd vorpd
    vxorpd vandnpd vunpcklps vunpckhps vunpcklpd vunpckhpd vshufps vshufpd
    vpshufd vpshuflw vpshufhw vpsllw vpsrlw vpsraw vpslld vpsrld vpsrad vpsllq
    vpsrlq vpslldq vpsrldq vpsllvd vpsrlvd vpsravd vpsllvq vpsrlvq vpermd
    vpermps vpermq vpermpd vpermilps vpermilpd vprolvd vprolvq vprorvd vprorvq
    vpsravq vpandd vpandq vpord vporq vpxord vpxorq vpandnd vpandnq vprold
    vprolq vprord vprorq vpsraq vpternlogd vpternlogq vpmullq vmovdqa32
    vmovdqa64 vmovdqu32 vmovdqu64 vmovaps vmovups vmovapd vpermt2b vpermt2w
    vpermt2d vpermt2q vpermt2ps vpermt2pd vpermi2d vpermi2q vpermw
    vpermb vmovshdup vmovsldup vmovddup""".split()


def avx512(f):
    """What 256 bits and masks have from AVX-512."""
    for m in ["vpermt2w", "vpermt2d", "vpermt2q", "vpermt2ps", "vpermt2pd",
              "vpermi2d", "vpermi2q", "vpermt2b"]:
        f.add(m, "y, y, y", f"vmovdqa %ymm0, %ymm2\n"
              f"{m} %ymm1, %ymm0, %ymm2",
              needs="avx512vbmi" if m[-1] == "b" else "avx512vl")
    f.add("vpermw", "y, y, y", "vpermw %ymm1, %ymm0, %ymm2", needs="avx512vl")
    f.add("vpermb", "y, y, y", "vpermb %ymm1, %ymm0, %ymm2",
          needs="avx512vbmi")
    for m in ["vpmovwb", "vpmovdw", "vpmovqd"]:
        f.add(m, "y, x", f"{m} %ymm0, %xmm2", needs="avx512vl")
        f.add(m + ".z", "z, y", f"{m} %zmm0, %ymm2", needs="avx512dq")
    for m in ["vpmovdb", "vpmovqb", "vpmovqw"]:
        f.add(m, "y, x", f"{m} %ymm0, %xmm2", needs="avx512vl")
        f.add(m + ".z", "z, x", f"{m} %zmm0, %xmm2", needs="avx512dq")
    for m in ["vextracti64x4", "vextractf64x4"]:
        f.add(m + ".z", "$1, z, y", f"{m} $1, %zmm0, %ymm2", needs="avx512dq")
    for m in ["vextracti32x4", "vextracti64x2", "vextractf32x4"]:
        f.add(m + ".z", "$1, z, x", f"{m} $1, %zmm0, %xmm2", needs="avx512dq")
    for m in ["vinserti64x4", "vinsertf64x4"]:
        f.add(m + ".z", "$1, y, z, z", f"{m} $1, %ymm1, %zmm0, %zmm2",
              needs="avx512dq")
    for m in ["vinserti32x4", "vinserti64x2", "vinsertf32x4"]:
        f.add(m + ".z", "$1, x, z, z", f"{m} $1, %xmm1, %zmm0, %zmm2",
              needs="avx512dq")
    for m in ["vshufi64x2", "vshufi32x4", "valignd", "valignq"]:
        f.add(m + ".z", "$2, z, z, z", f"{m} $2, %zmm1, %zmm0, %zmm2",
              needs="avx512dq")
    for m in ["bw", "bd", "bq", "wd", "wq", "dq"]:
        r = {"w": "y", "d": "y" if m[0] == "w" else "x",
             "q": "y" if m[0] == "d" else "x"}[m[1]]
        for k in ["vpmovzx", "vpmovsx"]:
            f.add(k + m + ".z", f"{r}, z", f"{k}{m} %{r}mm0, %zmm2",
                  needs="avx512dq")
    for m in "bwdq":
        f.add("vpbroadcast" + m, "r, y",
              f"vpbroadcast{m} {'%rax' if m == 'q' else '%eax'}, %ymm2",
              needs="avx512vl")
        f.add("vpbroadcast" + m + ".z", "x, z", f"vpbroadcast{m} %xmm0, %zmm2",
              needs="avx512dq")
        f.add("vpbroadcast" + m + ".z", "r, z",
              f"vpbroadcast{m} {'%rax' if m == 'q' else '%eax'}, %zmm2",
              needs="avx512dq")
    # A mask made from the operands, and used.
    for r, z in [("y", ""), ("z", ".z")]:
        a, b, d = [f"%{r}mm{i}" for i in range(3)]
        for t in "bwdq":
            move = {"b": "vmovdqu8", "w": "vmovdqu16", "d": "vmovdqa32",
                    "q": "vmovdqa64"}[t]
            use = f"\n{move} {b}, {d}{{%k1}}{{z}}"
            for m in ["vpcmpeq", "vpcmpgt"]:
                f.add(m + t + z + ".k", f"{r}, {r}, k",
                      f"{m}{t} {b}, {a}, %k1" + use, needs="avx512dq")
            for m in ["vptestm", "vptestnm"]:
                f.add(m + t + z + ".k", f"{r}, {r}, k",
                      f"{m}{t} {b}, {a}, %k1" + use, needs="avx512dq")
            f.add("vpcmp" + z + ".k", f"$1, {r}, {r}, k, u{t}",
                  f"vpcmpu{t} $1, {b}, {a}, %k1" + use, needs="avx512dq")
            f.add("vpcmp" + z + ".k", f"$6, {r}, {r}, k, {t}",
                  f"vpcmp{t} $6, {b}, {a}, %k1" + use, needs="avx512dq")
            f.add(move + z + ".k", f"{r}, {r}, k, z",
                  f"vpcmpu{t} $1, {b}, {a}, %k1" + use, needs="avx512dq")
            f.add(move + z + ".k", f"{r}, {r}, k",
                  f"vpcmpu{t} $1, {b}, {a}, %k1\n{move} {a}, {d}\n"
                  f"{move} {b}, {d}{{%k1}}", needs="avx512dq")
            f.add("vpblendm" + t + z + ".k", f"{r}, {r}, {r}, k",
                  f"vpcmpu{t} $1, {b}, {a}, %k1\n"
                  f"vpblendm{t} {b}, {a}, {d}{{%k1}}", needs="avx512dq")
            f.add("vpmovm2" + t + z + ".k", f"k, {r}",
                  f"vpcmpu{t} $1, {b}, {a}, %k1\nvpmovm2{t} %k1, {d}",
                  needs="avx512dq")
            f.add("vpmov" + t + "2m" + z + ".k", f"{r}, k",
                  f"vpmov{t}2m {a}, %k1" + use, needs="avx512dq")
        for m in ["vpaddd", "vpsubd", "vpandd", "vpord", "vpxord", "vpaddq",
                  "vpsubq", "vpandq", "vporq", "vpxorq", "vpsubb", "vpaddb",
                  "vpsubw", "vpaddw"]:
            f.add(m + z + ".k", f"{r}, {r}, {r}, k",
                  f"vpcmpu{m[-1]} $1, {b}, {a}, %k1\nvmovdqa64 {a}, {d}\n"
                  f"{m} {b}, {a}, {d}{{%k1}}", needs="avx512dq")
        for m in ["vpternlogd", "vpternlogq"]:
            f.add(m + z + ".k", f"$255, {r}, {r}, {r}, k, z",
                  f"vpcmpu{m[-1]} $1, {b}, {a}, %k1\n"
                  f"{m} $255, {d}, {d}, {d}{{%k1}}{{z}}", needs="avx512dq")
    for m in ["kand", "kor", "kxor", "kandn", "kxnor"]:
        for t in "bwdq":
            f.add(m + t + ".k", "k, k, k",
                  "vpmovb2m %zmm0, %k1\nvpmovb2m %zmm1, %k2\n"
                  f"{m}{t} %k1, %k2, %k1\nvpmovm2b %k1, %zmm2",
                  needs="avx512dq")
    for t in "bwdq":
        a, d = ("%rax", "%rdx") if t == "q" else ("%eax", "%edx")
        f.add("kmov" + t + ".k", "r, k and k, r",
              f"kmov{t} {a}, %k1\nkmov{t} %k1, {d}", needs="avx512dq")
        f.add("knot" + t + ".k", "k, k",
              f"kmov{t} {a}, %k1\nknot{t} %k1, %k1\nkmov{t} %k1, {d}",
              needs="avx512dq")


def x86_64():
    """a is in rax and xmm0, b in rbx and xmm1, d goes to rdx and xmm2, rcx is
    free and xmm3 is zero. Mnemonics are AT&T's, as LLVM prints them."""
    f = Forms()
    sizes = {"b": ("%al", "%bl", "%dl"), "w": ("%ax", "%bx", "%dx"),
             "l": ("%eax", "%ebx", "%edx"), "q": ("%rax", "%rbx", "%rdx")}
    copy = "movq %rax, %rdx\n"
    for s, (a, b, d) in sizes.items():
        for m in ["add", "sub", "and", "or", "xor"]:
            f.add(m + s, "r, r", copy + f"{m}{s} {b}, {d}")
        for m in ["adc", "sbb"]:
            f.add(m + s, "r, r", copy + f"cmpq $5, %rbx\n{m}{s} {b}, {d}")
        for m in ["cmp", "test"]:
            f.add(m + s, "r, r", f"{m}{s} {b}, {a}\nsetb %dl")
        for m in ["not", "neg", "inc", "dec"]:
            f.add(m + s, "r", copy + f"{m}{s} {d}")
        for m in ["shl", "shr", "sar", "rol", "ror"]:
            f.add(m + s, "$3, r", copy + f"{m}{s} $3, {d}")
            f.add(m + s, "%cl, r", copy + f"{m}{s} %cl, {d}",
                  before="movq %rbx, %rcx")
        f.add("mov" + s, "r, r", f"mov{s} {a}, {d}")
        f.add("mov" + s, "r, m and m, r",
              f"mov{s} {a}, -8(%rsp)\nmov{s} -8(%rsp), {d}")
        if s != "b":
            f.add("imul" + s, "r, r", copy + f"imul{s} {b}, {d}")
            f.add("imul" + s, "$, r, r", f"imul{s} $113, {a}, {d}")
            f.add("bt" + s, "$3, r", f"bt{s} $3, {a}\nsetb %dl")
            f.add("cmov", s, copy + f"testq %rbx, %rbx\ncmovne{s} {b}, {d}")
            f.add("popcnt" + s, "r", f"popcnt{s} {a}, {d}", needs="popcnt")
            f.add("lzcnt" + s, "r", f"lzcnt{s} {a}, {d}", needs="lzcnt")
            f.add("tzcnt" + s, "r", f"tzcnt{s} {a}, {d}", needs="bmi")
            f.add("shld" + s, "$3, r, r", copy + f"shld{s} $3, {b}, {d}")
            f.add("shrd" + s, "$3, r, r", copy + f"shrd{s} $3, {b}, {d}")
        if s in "lq":
            f.add("lea" + s, "(r, r)", f"lea{s} (%rax,%rbx), {d}")
            f.add("lea" + s, "$(r, r, 4)", f"lea{s} 7(%rax,%rbx,4), {d}")
            f.add("bswap" + s, "r", copy + f"bswap{s} {d}")
            for m in ["shlx", "shrx", "sarx"]:
                f.add(m + s, "r, r, r", f"{m}{s} {b}, {a}, {d}", needs="bmi2")
            f.add("rorx" + s, "$3, r, r", f"rorx{s} $3, {a}, {d}",
                  needs="bmi2")
            f.add("andn" + s, "r, r, r", f"andn{s} {b}, {a}, {d}", needs="bmi")
            for m in ["blsi", "blsr", "blsmsk"]:
                f.add(m + s, "r, r", f"{m}{s} {a}, {d}", needs="bmi")
            f.add("bzhi" + s, "r, r, r", f"bzhi{s} {b}, {a}, {d}",
                  needs="bmi2")
            wide = {"l": ("%eax", "%ebx"), "q": ("%rax", "%rbx")}[s]
            f.add("mul" + s, "r",
                  f"movq %rax, %rcx\nmul{s} {wide[1]}\nmovq %rcx, %rax")
            f.add("mulx" + s, "r, r, r",
                  copy + f"mulx{s} {b}, {'%ecx' if s == 'l' else '%rcx'}, {d}",
                  needs="bmi2")
    for m in ["mul", "imul"]:
        f.add(m + "b", "r", f"movq %rax, %rcx\n{m}b %bl\nmovq %rax, %rdx\n"
              "movq %rcx, %rax")
    for m in ["movzbl", "movsbl"]:
        f.add(m, "r, r", f"{m} %al, %edx")
    for m in ["movzwl", "movswl"]:
        f.add(m, "r, r", f"{m} %ax, %edx")
    f.add("movsbq", "r, r", "movsbq %al, %rdx")
    f.add("movswq", "r, r", "movswq %ax, %rdx")
    f.add("movslq", "r, r", "movslq %eax, %rdx")
    f.add("set", "r", "cmpq %rbx, %rax\nsetb %dl")
    f.add("set", "r", "cmpq %rbx, %rax\nsete %dl")
    f.add("cltd", "", "movq %rax, %rcx\ncltd\nmovq %rcx, %rax")
    f.add("cqto", "", "movq %rax, %rcx\ncqto\nmovq %rcx, %rax")
    f.add("cltq", "", copy + "cltq\nxchgq %rax, %rdx")
    f.add("adcxq", "r, r", copy + "adcxq %rbx, %rdx", needs="adx")
    f.add("adoxq", "r, r", copy + "adoxq %rbx, %rdx", needs="adx")

    def vector(m, needs="", imm=None, ymm=True):
        at = f"${imm}, " if imm is not None else ""
        f.add(m, f"{at}x, x", f"movdqa %xmm0, %xmm2\n{m} {at}%xmm1, %xmm2",
              needs=needs)
        f.add("v" + m, f"{at}x, x, x", f"v{m} {at}%xmm1, %xmm0, %xmm2",
              needs="avx")
        if ymm:
            f.add("v" + m, f"{at}y, y, y", f"v{m} {at}%ymm1, %ymm0, %ymm2",
                  needs="avx2")

    def unary(m, needs="", imm=None, ymm=True):
        at = f"${imm}, " if imm is not None else ""
        f.add(m, f"{at}x, x", f"{m} {at}%xmm0, %xmm2", needs=needs)
        f.add("v" + m, f"{at}x, x", f"v{m} {at}%xmm0, %xmm2", needs="avx")
        if ymm:
            f.add("v" + m, f"{at}y, y", f"v{m} {at}%ymm0, %ymm2",
                  needs="avx2")

    for m in """paddb paddw paddd paddq psubb psubw psubd psubq pand pandn por
                pxor pcmpeqb pcmpeqw pcmpeqd pcmpgtb pcmpgtw pcmpgtd pmullw
                pmulhw pmulhuw pmuludq pmaddwd pminub pmaxub pminsw pmaxsw
                paddusb paddusw psubusb psubusw paddsb paddsw psubsb psubsw
                pavgb pavgw psadbw packuswb packsswb packssdw punpcklbw
                punpcklwd punpckldq punpcklqdq punpckhbw punpckhwd punpckhdq
                punpckhqdq""".split():
        vector(m)
    for m in ["pshufb", "phaddd", "pmulhrsw", "pmaddubsw"]:
        vector(m, needs="ssse3")
    vector("palignr", needs="ssse3", imm=5)
    for m in ["pmulld", "pmuldq", "pcmpeqq", "pminud", "pmaxud", "pminuw",
              "pmaxuw", "pminsd", "pmaxsd", "pminsb", "pmaxsb", "packusdw"]:
        vector(m, needs="sse4.1")
    vector("pblendw", needs="sse4.1", imm=0x5a)
    for m in ["andps", "orps", "xorps", "andnps", "andpd", "orpd", "xorpd",
              "andnpd", "unpcklps", "unpckhps", "unpcklpd", "unpckhpd"]:
        f.add(m, "x, x", f"movdqa %xmm0, %xmm2\n{m} %xmm1, %xmm2")
        f.add("v" + m, "x, x, x", f"v{m} %xmm1, %xmm0, %xmm2", needs="avx")
        f.add("v" + m, "y, y, y", f"v{m} %ymm1, %ymm0, %ymm2", needs="avx")
    for m in ["shufps", "shufpd"]:
        f.add(m, "$2, x, x", f"movdqa %xmm0, %xmm2\n{m} $2, %xmm1, %xmm2")
        f.add("v" + m, "$2, y, y, y", f"v{m} $2, %ymm1, %ymm0, %ymm2",
              needs="avx")
    for m in ["pshufd", "pshuflw", "pshufhw"]:
        unary(m, imm=0x1b)
    for m, k in [("w", 3), ("d", 7), ("q", 13)]:
        for d in ["psll", "psrl", "psra"]:
            if d + m == "psraq":
                continue
            f.add(d + m, "$, x", f"movdqa %xmm0, %xmm2\n{d}{m} ${k}, %xmm2")
            f.add(d + m, "x, x", f"movdqa %xmm0, %xmm2\n{d}{m} %xmm1, %xmm2")
            for r, n in [("x", "avx"), ("y", "avx2")]:
                f.add("v" + d + m, f"$, {r}, {r}",
                      f"v{d}{m} ${k}, %{r}mm0, %{r}mm2", needs=n)
                f.add("v" + d + m, f"x, {r}, {r}",
                      f"v{d}{m} %xmm1, %{r}mm0, %{r}mm2", needs=n)
    for m in ["pslldq", "psrldq"]:
        f.add(m, "$5, x", f"movdqa %xmm0, %xmm2\n{m} $5, %xmm2")
        f.add("v" + m, "$5, x, x", f"v{m} $5, %xmm0, %xmm2", needs="avx")
        f.add("v" + m, "$5, y, y", f"v{m} $5, %ymm0, %ymm2", needs="avx2")
    for m in ["vpsllvd", "vpsrlvd", "vpsravd", "vpsllvq", "vpsrlvq", "vpermd",
              "vpermps"]:
        f.add(m, "y, y, y", f"{m} %ymm1, %ymm0, %ymm2", needs="avx2")
    f.add("vpblendd", "$90, y, y, y", "vpblendd $90, %ymm1, %ymm0, %ymm2",
          needs="avx2")
    f.add("vperm2i128", "$33, y, y, y",
          "vperm2i128 $33, %ymm1, %ymm0, %ymm2", needs="avx2")
    f.add("vperm2f128", "$33, y, y, y",
          "vperm2f128 $33, %ymm1, %ymm0, %ymm2", needs="avx")
    f.add("vinserti128", "$1, x, y, y",
          "vinserti128 $1, %xmm1, %ymm0, %ymm2", needs="avx2")
    f.add("vinsertf128", "$1, x, y, y",
          "vinsertf128 $1, %xmm1, %ymm0, %ymm2", needs="avx")
    f.add("vextracti128", "$1, y, x", "vextracti128 $1, %ymm0, %xmm2",
          needs="avx2")
    f.add("vextractf128", "$1, y, x", "vextractf128 $1, %ymm0, %xmm2",
          needs="avx")
    for m in ["vpermq", "vpermpd"]:
        f.add(m, "$27, y, y", f"{m} $27, %ymm0, %ymm2", needs="avx2")
    for m in ["movshdup", "movsldup", "movddup"]:
        f.add("v" + m, "y, y", f"v{m} %ymm0, %ymm2", needs="avx")
    for m in ["vpermilps", "vpermilpd"]:
        f.add(m, "$9, y, y", f"{m} $9, %ymm0, %ymm2", needs="avx")
    for m in "bwdq":
        f.add("vpbroadcast" + m, "x, y", f"vpbroadcast{m} %xmm0, %ymm2",
              needs="avx2")
    for m in ["pblendvb"]:
        f.add(m, "x, x, x", f"movdqa %xmm0, %xmm2\nmovdqa %xmm1, %xmm4\n"
              f"movdqa %xmm0, %xmm5\nmovdqa %xmm1, %xmm0\n"
              f"{m} %xmm0, %xmm4, %xmm2\nmovdqa %xmm5, %xmm0",
              needs="sse4.1")
        f.add("v" + m, "y, y, y, y", f"v{m} %ymm0, %ymm1, %ymm0, %ymm2",
              needs="avx2")
    for m in ["bw", "bd", "bq", "wd", "wq", "dq"]:
        for k in ["pmovzx", "pmovsx"]:
            f.add(k + m, "x, x", f"{k}{m} %xmm0, %xmm2", needs="sse4.1")
            f.add("v" + k + m, "x, x", f"v{k}{m} %xmm0, %xmm2", needs="avx")
            f.add("v" + k + m, "x, y", f"v{k}{m} %xmm0, %ymm2", needs="avx2")
    for m in ["movdqa", "movdqu", "movaps", "movups", "movapd"]:
        f.add(m, "x, x", f"{m} %xmm0, %xmm2")
        f.add(m, "x, m and m, x",
              f"{m} %xmm0, -24(%rsp)\n{m} -24(%rsp), %xmm2"
              if m in ("movdqu", "movups") else f"{m} %xmm0, -32(%r8)\n"
              f"{m} -32(%r8), %xmm2")
        f.add("v" + m, "y, y", f"v{m} %ymm0, %ymm2", needs="avx")
        f.add("v" + m, "y, m and m, y",
              f"v{m} %ymm0, -32(%r8)\nv{m} -32(%r8), %ymm2", needs="avx")
    for m in """vprolvd vprolvq vprorvd vprorvq vpsravq vpandd vpandq vpord
                vporq vpxord vpxorq vpandnd vpandnq""".split():
        f.add(m, "y, y, y", f"{m} %ymm1, %ymm0, %ymm2", needs="avx512vl")
    f.add("vpmullq", "y, y, y", "vpmullq %ymm1, %ymm0, %ymm2",
          needs="avx512dq")
    for m in ["vprold", "vprolq", "vprord", "vprorq", "vpsraq"]:
        f.add(m, "$7, y, y", f"{m} $7, %ymm0, %ymm2", needs="avx512vl")
    for m in ["vpternlogd", "vpternlogq"]:
        f.add(m, "$202, y, y, y", f"vmovdqa %ymm0, %ymm2\n"
              f"{m} $202, %ymm1, %ymm0, %ymm2", needs="avx512vl")
    for m in ["vmovdqa32", "vmovdqa64", "vmovdqu32", "vmovdqu64"]:
        f.add(m, "y, m and m, y", f"{m} %ymm0, -32(%r8)\n"
              f"{m} -32(%r8), %ymm2", needs="avx512vl")
    vector("phaddw", needs="ssse3")
    vector("psignb", needs="ssse3")
    for w, (a, b, d) in {"l": ("%eax", "%ebx", "%edx"),
                         "q": ("%rax", "%rbx", "%rdx")}.items():
        # The second operand says which bits: here any that it may name.
        f.add("bextr" + w, "r, r, r", f"bextr{w} {b}, {a}, {d}", needs="bmi")
    f.add("insertq", "$8, $16, x, x",
          "movdqa %xmm0, %xmm2\ninsertq $8, $16, %xmm1, %xmm2", needs="sse4a")
    f.add("extrq", "$8, $16, x",
          "movdqa %xmm0, %xmm2\nextrq $8, $16, %xmm2", needs="sse4a")
    avx512(f)
    # What the vectoriser moves integers with as well as floats.
    for m in ["movhlps", "movlhps", "blendps", "blendpd", "insertps"]:
        n = "" if m[:3] == "mov" else "$2, "
        ops = ("$2, " if n else "") + "x, x"
        f.add(m, ops, f"movdqa %xmm0, %xmm2\n{m} {n}%xmm1, %xmm2",
              needs="sse4.1" if n else "")
        f.add("v" + m, ops + ", x", f"v{m} {n}%xmm1, %xmm0, %xmm2",
              needs="avx")
    for m in ["blendps", "blendpd"]:
        f.add("v" + m, "$2, y, y, y", f"v{m} $2, %ymm1, %ymm0, %ymm2",
              needs="avx")
    for m in ["movshdup", "movsldup"]:
        f.add(m, "x, x", f"{m} %xmm0, %xmm2", needs="sse4.1")
    f.add("movddup", "x, x", "movddup %xmm0, %xmm2", needs="sse4.1")
    f.add("extractps", "$1, x, r", "extractps $1, %xmm0, %edx",
          needs="sse4.1")
    f.add("vextractps", "$1, x, r", "vextractps $1, %xmm0, %edx", needs="avx")
    for m in ["vbroadcastss", "vbroadcastsd"]:
        f.add(m, "x, y", f"{m} %xmm0, %ymm2", needs="avx2")
    for m in ["blendvps", "blendvpd"]:
        f.add(m, "x, x, x", f"movdqa %xmm0, %xmm2\nmovdqa %xmm1, %xmm4\n"
              f"movdqa %xmm0, %xmm5\nmovdqa %xmm1, %xmm0\n"
              f"{m} %xmm0, %xmm4, %xmm2\nmovdqa %xmm5, %xmm0",
              needs="sse4.1")
        f.add("v" + m, "y, y, y, y", f"v{m} %ymm0, %ymm1, %ymm0, %ymm2",
              needs="avx")
    # Between the two kinds of register, there and back.
    f.add("movd", "r, x and x, r", "movd %eax, %xmm2\nmovd %xmm2, %edx")
    f.add("vmovd", "r, x and x, r", "vmovd %eax, %xmm2\nvmovd %xmm2, %edx",
          needs="avx")
    f.add("movq", "r, x and x, r", "movq %rax, %xmm2\nmovq %xmm2, %rdx")
    f.add("vmovq", "r, x and x, r", "vmovq %rax, %xmm2\nvmovq %xmm2, %rdx",
          needs="avx")
    f.add("movss", "x, x", "movdqa %xmm0, %xmm2\nmovss %xmm1, %xmm2")
    f.add("vmovss", "x, m and m, x",
          "vmovss %xmm0, -8(%rsp)\nvmovss -8(%rsp), %xmm2", needs="avx")
    f.add("movsd", "x, x", "movdqa %xmm0, %xmm2\nmovsd %xmm1, %xmm2")
    f.add("vmovsd", "x, m and m, x",
          "vmovsd %xmm0, -8(%rsp)\nvmovsd -8(%rsp), %xmm2", needs="avx")
    for m, k in [("pmovmskb", ""), ("movmskps", ""), ("movmskpd", "")]:
        f.add(m, "x, r", f"{m} %xmm0, %edx\nmovq %rax, %rax")
        f.add("v" + m, "y, r", f"v{m} %ymm0, %edx",
              needs="avx2" if m == "pmovmskb" else "avx")
    for m, r in [("b", "%edx"), ("w", "%edx"), ("d", "%edx"), ("q", "%rdx")]:
        n = "" if m == "w" else "sse4.1"
        a = "%rax" if m == "q" else "%eax"
        f.add("pextr" + m, "$1, x, r", f"pextr{m} $1, %xmm0, {r}", needs=n)
        f.add("vpextr" + m, "$1, x, r", f"vpextr{m} $1, %xmm0, {r}",
              needs="avx")
        f.add("pinsr" + m, "$1, r, x",
              f"movdqa %xmm1, %xmm2\npinsr{m} $1, {a}, %xmm2", needs=n)
        f.add("vpinsr" + m, "$1, r, x, x",
              f"vpinsr{m} $1, {a}, %xmm1, %xmm2", needs="avx")
    f.add("ptest", "x, x", "ptest %xmm1, %xmm0\nsetb %dl", needs="sse4.1")
    f.add("vptest", "y, y", "vptest %ymm1, %ymm0\nsetb %dl", needs="avx")
    for m in ["aesenc", "aesenclast", "aesdec", "aesdeclast"]:
        f.add(m, "x, x", f"movdqa %xmm0, %xmm2\n{m} %xmm1, %xmm2", needs="aes")
        f.add("v" + m, "x, x, x", f"v{m} %xmm1, %xmm0, %xmm2", needs="avx")
    f.add("pclmulqdq", "$0, x, x",
          "movdqa %xmm0, %xmm2\npclmulqdq $0, %xmm1, %xmm2", needs="pclmul")
    f.add("vpclmulqdq", "$0, x, x, x", "vpclmulqdq $0, %xmm1, %xmm0, %xmm2",
          needs="avx")
    # The divisions are here to be found.
    f.add("divl", "r", "movq %rax, %rcx\nxorl %edx, %edx\norl $1, %ebx\n"
          "divl %ebx\nmovq %rax, %rdx\nmovq %rcx, %rax")
    f.add("divq", "r", "movq %rax, %rcx\nxorl %edx, %edx\norq $1, %rbx\n"
          "divq %rbx\nmovq %rax, %rdx\nmovq %rcx, %rax")
    f.add("!differs", "one more addition where b is even",
          "movl %ebx, %edx\nandl $1, %edx\ndecl %edx\njz 1f\n"
          "addq $0, %rax\n1:")
    f.add("!same", "", "movl $3, %edx\nimull %edx, %edx")
    for key, form, needs, before, body in list(f.rows):
        if key in ON_512 and "%ymm" in body:
            wide = body.replace("%ymm", "%zmm") \
                .replace("vmovdqa %zmm", "vmovdqa64 %zmm") \
                .replace("-32(%r8)", "-64(%r8)")
            f.add(key + ".z", form.replace("y", "z"), wide,
                  needs=needs if needs == "avx512vbmi" else "avx512dq")
    begin = ["movq (%rdi), %rax", "movq 64(%rdi), %rbx",
             "leaq -64(%rsp), %r8", "andq $-64, %r8"]
    begin_v = "movdqu (%rdi), %xmm0\nmovdqu 64(%rdi), %xmm1"
    begin_z = "vmovdqu64 (%rdi), %zmm0\nvmovdqu64 64(%rdi), %zmm1"
    begin_y = "vmovdqu (%rdi), %ymm0\nvmovdqu 64(%rdi), %ymm1"

    def function(name, row):
        key, _, needs, before, body = row
        vec = any(f"%{r}mm2" in body for r in "xyz")
        any_vec = any(f"%{r}mm" in body for r in "xyz")
        z = "%zmm" in body
        gpr = "%edx" in body or "%rdx" in body or "%dl" in body \
            or "%dx" in body
        wide = needs.startswith("avx")
        # The next one waits for this answer, of which nothing is left.
        if gpr:
            then = "andq $0, %rdx\norq %rdx, %rax"
            if any_vec:
                then += "\n" + ("vmovq %rdx, %xmm4\nvpor %ymm4, %ymm0, %ymm0"
                                if wide and needs != "avx" else
                                "vmovq %rdx, %xmm4\nvpor %xmm4, %xmm0, %xmm4\n"
                                "vorps %ymm4, %ymm0, %ymm0" if wide else
                                "movq %rdx, %xmm4\npor %xmm4, %xmm0")
        elif vec and z:
            then = "vpandq %zmm3, %zmm2, %zmm2\nvporq %zmm2, %zmm0, %zmm0"
        elif vec and wide:
            then = "vandps %ymm3, %ymm2, %ymm2\nvorps %ymm2, %ymm0, %ymm0"
        elif vec:
            then = "pand %xmm3, %xmm2\npor %xmm2, %xmm0"
        else:
            then = ""
        if "divl" in key or "divq" in key:
            then = "andq $0, %rdx\norq %rdx, %rax"
        start = "\n".join(begin + [before])
        zero = ""
        if any_vec:
            start += "\n" + (begin_z if z else begin_y if wide else begin_v)
            zero = "vxorps %xmm3, %xmm3, %xmm3" if wide else \
                "pxor %xmm3, %xmm3"
        end = "vzeroupper" if any_vec and wide else ""
        lines = "\n".join([start, zero, ".rept %d" % TIMES, body, then,
                           ".endr", end])
        return c_function(name, lines, '"rax", "rbx", "rcx", "rdx", "r8", '
                          '"xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", '
                          '"k1", "k2", "cc", "memory"', "leaq -256(%rsp), %rsp",
                          "leaq 256(%rsp), %rsp")
    return f.rows, function


def sve(f):
    """SVE on whole vectors, whose low 128 bits are v0 and v1's."""
    on = "ptrue p0.%s\n"
    for t in "bhsd":
        for m in ["add", "sub", "cnot", "neg", "mul", "umax", "umin", "smax",
                  "smin", "lsl", "lsr", "asr", "and", "orr", "eor", "bic"]:
            f.add(m + ".z", f"z.{t}, p/m, z.{t}, z.{t}", on % t +
                  f"movprfx z2, z0\n{m} z2.{t}, p0/m, " +
                  (f"z1.{t}" if m in ("cnot", "neg") else
                   f"z2.{t}, z1.{t}"), needs="SVE")
        for m in ["add", "sub", "zip1", "zip2", "uzp1", "uzp2", "trn1", "trn2",
                  "uqadd", "uqsub"]:
            f.add(m + ".z", f"z.{t}, z.{t}, z.{t}",
                  f"{m} z2.{t}, z0.{t}, z1.{t}", needs="SVE")
        for m in ["lsl", "lsr", "asr"]:
            f.add(m + ".z", f"z.{t}, z.{t}, #3", f"{m} z2.{t}, z0.{t}, #3",
                  needs="SVE")
        for m in ["orv", "andv", "eorv", "umaxv", "uminv"]:
            f.add(m + ".z", f"{t}, p, z.{t}", on % t +
                  f"{m} {t}2, p0, z0.{t}", needs="SVE")
        f.add("uaddv.z", f"d, p, z.{t}", on % t + f"uaddv d2, p0, z0.{t}",
              needs="SVE")
        for m in ["mla", "mls"]:
            f.add(m + ".z", f"z.{t}, p/m, z.{t}, z.{t}", on % t +
                  f"movprfx z2, z1\n{m} z2.{t}, p0/m, z0.{t}, z1.{t}",
                  needs="SVE")
    for m in ["and", "orr", "eor", "bic"]:
        f.add(m + ".z", "z.d, z.d, z.d", f"{m} z2.d, z0.d, z1.d", needs="SVE")


def arm64():
    """a is in x9 and v0, b in x10 and v1, d goes to x11 and v2, x12 is free
    and v3 is zero. A key ends in .r for general registers, .v for others."""
    f = Forms()
    for w in "wx":
        a, b, d, z = (w + "9", w + "10", w + "11", w + "zr")
        for m in ["add", "sub", "and", "orr", "eor", "bic", "orn", "eon",
                  "adds", "subs", "ands", "bics"]:
            f.add(m + ".r", f"{w}, {w}, {w}", f"{m} {d}, {a}, {b}")
            if m not in ("adds", "subs"):
                f.add(m + ".r", f"{w}, {w}, {w}, lsl #7",
                      f"{m} {d}, {a}, {b}, lsl #7")
        f.add("movk.r", f"{w}, #, lsl #16",
              f"mov {d}, {a}\nmovk {d}, #113, lsl #16")
        f.add("add.r", f"{w}, {w}, #113", f"add {d}, {a}, #113")
        f.add("subs.r", f"{w}, {w}, #113", f"subs {d}, {a}, #113")
        for m in ["adc", "sbc", "adcs", "sbcs"]:
            f.add(m + ".r", f"{w}, {w}, {w}",
                  f"cmp {a}, #5\n{m} {d}, {a}, {b}")
        for m in ["csel", "csinc", "csinv", "csneg"]:
            f.add(m + ".r", f"{w}, {w}, {w}",
                  f"cmp {b}, #1\n{m} {d}, {a}, {b}, hi")
        for m in ["ccmp", "ccmn"]:
            f.add(m + ".r", f"{w}, {w}",
                  f"cmp {b}, #1\n{m} {a}, {b}, #2, hi\ncset {d}, eq")
        for m in ["lsl", "lsr", "asr", "ror"]:
            f.add(m + ".r", f"{w}, {w}, {w}", f"{m} {d}, {a}, {b}")
        f.add("ubfm.r", f"{w}, {w}, #", f"ubfm {d}, {a}, #3, #20")
        f.add("sbfm.r", f"{w}, {w}, #", f"sbfm {d}, {a}, #3, #20")
        f.add("bfm.r", f"{w}, {w}, #",
              f"mov {d}, {b}\nbfm {d}, {a}, #3, #20")
        f.add("extr.r", f"{w}, {w}, {w}, #", f"extr {d}, {a}, {b}, #7")
        f.add("madd.r", f"{w}, {w}, {w}, {w}", f"madd {d}, {a}, {b}, {a}")
        f.add("msub.r", f"{w}, {w}, {w}, {w}", f"msub {d}, {a}, {b}, {a}")
        for m in ["rbit", "rev", "rev16", "clz", "cls"]:
            f.add(m + ".r", f"{w}, {w}", f"{m} {d}, {a}")
        f.add("ldr.r", f"{w}, m, after str",
              f"str {a}, [sp, #16]\nldr {d}, [sp, #16]")
        f.add("str.r", f"{w}, m", f"str {a}, [sp, #16]\nldr {d}, [sp, #16]")
        f.add("ldp.r", f"{w}, {w}, m, after stp",
              f"stp {a}, {b}, [sp, #16]\nldp {d}, {w}12, [sp, #16]")
        f.add("stp.r", f"{w}, {w}, m",
              f"stp {a}, {b}, [sp, #16]\nldp {d}, {w}12, [sp, #16]")
        # The divisions are here to be found.
        f.add("udiv.r", f"{w}, {w}, {w}", f"udiv {d}, {a}, {b}")
    f.add("rev32.r", "x, x", "rev32 x11, x9")
    for s in ["b", "h"]:
        f.add("ldr%s.r" % s, "w, m, after str" + s,
              f"str{s} w9, [sp, #16]\nldr{s} w11, [sp, #16]")
        f.add("str%s.r" % s, "w, m",
              f"str{s} w9, [sp, #16]\nldr{s} w11, [sp, #16]")
        f.add("ldrs%s.r" % s, "w, m",
              f"str{s} w9, [sp, #16]\nldrs{s} w11, [sp, #16]")
    f.add("ldrsw.r", "x, m", "str w9, [sp, #16]\nldrsw x11, [sp, #16]")
    for m in ["smaddl", "umaddl", "smsubl", "umsubl"]:
        f.add(m + ".r", "x, w, w, x", f"{m} x11, w9, w10, x9")
    for m in ["smulh", "umulh"]:
        f.add(m + ".r", "x, x, x", f"{m} x11, x9, x10")

    def three(m, shapes, needs="", keep=False):
        for t in shapes:
            f.add(m + ".v", ", ".join([t] * 3),
                  ("mov v2.16b, v1.16b\n" if keep else "") +
                  f"{m} v2.{t}, v0.{t}, v1.{t}", needs=needs)

    def two(m, shapes):
        for t in shapes:
            f.add(m + ".v", f"{t}, {t}", f"{m} v2.{t}, v0.{t}")

    all_, no_d = ["16b", "8h", "4s", "2d"], ["16b", "8h", "4s"]
    for m in ["add", "sub", "cmeq", "cmhi", "cmhs", "cmgt", "cmge", "cmtst",
              "ushl", "sshl", "zip1", "zip2", "uzp1", "uzp2", "trn1", "trn2",
              "addp", "uqadd", "uqsub", "sqadd", "sqsub"]:
        three(m, all_)
    for m in ["mul", "umax", "umin", "smax", "smin", "umaxp", "uminp",
              "uabd", "sabd", "uhadd", "urhadd"]:
        three(m, no_d)
    for m in ["mla", "mls", "uaba"]:
        three(m, no_d, keep=True)
    for m in ["and", "orr", "eor", "bic", "orn"]:
        three(m, ["16b", "8b"])
    for m in ["bsl", "bit", "bif"]:
        three(m, ["16b", "8b"], keep=True)
    for m in ["neg", "abs"]:
        two(m, all_)
    for m in ["not", "rbit", "cnt"]:
        two(m, ["16b"])
    two("rev64", no_d)
    two("rev32", ["16b", "8h"])
    two("rev16", ["16b"])
    two("clz", no_d)
    for m in ["cmeq", "cmge", "cmgt", "cmle", "cmlt"]:
        for t in all_:
            f.add(m + ".v", f"{t}, {t}, #0", f"{m} v2.{t}, v0.{t}, #0")
    for m in ["shl", "ushr", "sshr"]:
        for t in all_:
            f.add(m + ".v", f"{t}, {t}, #3", f"{m} v2.{t}, v0.{t}, #3")
    for m in ["sli", "sri", "usra", "ssra"]:
        for t in all_:
            f.add(m + ".v", f"{t}, {t}, #3",
                  f"mov v2.16b, v1.16b\n{m} v2.{t}, v0.{t}, #3")
    for n, w in [("8b", "8h"), ("4h", "4s"), ("2s", "2d")]:
        f.add("xtn.v", f"{n}, {w}", f"xtn v2.{n}, v0.{w}")
        f.add("shrn.v", f"{n}, {w}, #3", f"shrn v2.{n}, v0.{w}, #3")
        for m in ["ushll", "sshll"]:
            f.add(m + ".v", f"{w}, {n}, #3", f"{m} v2.{w}, v0.{n}, #3")
        for m in ["umull", "smull", "uaddl", "usubl", "saddl", "ssubl"]:
            f.add(m + ".v", f"{w}, {n}, {n}", f"{m} v2.{w}, v0.{n}, v1.{n}")
        for m in ["umlal", "umlsl", "smlal", "smlsl"]:
            f.add(m + ".v", f"{w}, {n}, {n}",
                  f"mov v2.16b, v1.16b\n{m} v2.{w}, v0.{n}, v1.{n}")
        for m in ["uaddw", "usubw"]:
            f.add(m + ".v", f"{w}, {w}, {n}", f"{m} v2.{w}, v0.{w}, v1.{n}")
    for h, w in [("16b", "8h"), ("8h", "4s"), ("4s", "2d")]:
        f.add("xtn2.v", f"{h}, {w}", f"mov v2.16b, v1.16b\n"
              f"xtn2 v2.{h}, v0.{w}")
        for m in ["ushll2", "sshll2"]:
            f.add(m + ".v", f"{w}, {h}, #3", f"{m} v2.{w}, v0.{h}, #3")
        for m in ["umull2", "smull2", "uaddl2"]:
            f.add(m + ".v", f"{w}, {h}, {h}", f"{m} v2.{w}, v0.{h}, v1.{h}")
        f.add("umlal2.v", f"{w}, {h}, {h}",
              f"mov v2.16b, v1.16b\numlal2 v2.{w}, v0.{h}, v1.{h}")
        f.add("uadalp.v", f"{w}, {h}",
              f"mov v2.16b, v1.16b\nuadalp v2.{w}, v0.{h}")
        f.add("uaddlp.v", f"{w}, {h}", f"uaddlp v2.{w}, v0.{h}")
    for m in ["addv", "umaxv", "uminv"]:
        for r, t in [("b", "16b"), ("h", "8h"), ("s", "4s")]:
            f.add(m + ".v", f"{r}, {t}", f"{m} {r}2, v0.{t}")
    for r, t in [("h", "16b"), ("s", "8h"), ("d", "4s")]:
        f.add("uaddlv.v", f"{r}, {t}", f"uaddlv {r}2, v0.{t}")
    f.add("ext.v", "16b, 16b, 16b, #5", "ext v2.16b, v0.16b, v1.16b, #5")
    f.add("tbl.v", "16b, {16b}, 16b", "tbl v2.16b, {v0.16b}, v1.16b")
    f.add("tbl.v", "16b, {16b, 16b}, 16b",
          "tbl v2.16b, {v0.16b, v1.16b}, v0.16b")
    for t, r in [("16b", "w9"), ("8h", "w9"), ("4s", "w9"), ("2d", "x9")]:
        lane = t[-1]
        f.add("dup.v", f"{t}, r", f"dup v2.{t}, {r}")
        f.add("dup.v", f"{t}, {lane}[1]", f"dup v2.{t}, v0.{lane}[1]")
        f.add("ins.v", f"{lane}[1], r",
              f"mov v2.16b, v1.16b\nins v2.{lane}[1], {r}")
        f.add("ins.v", f"{lane}[1], {lane}[0]",
              f"mov v2.16b, v1.16b\nins v2.{lane}[1], v0.{lane}[0]")
        f.add("umov.v", f"r, {lane}[1]",
              f"umov {'x11' if lane == 'd' else 'w11'}, v0.{lane}[1]")
        f.add("mov.v", f"{lane}, {lane}[1]", f"mov {lane}2, v0.{lane}[1]")
        f.add("ld1.v", f"{lane}[1], m",
              f"mov v2.16b, v1.16b\nstr {lane}0, [sp, #16]\nadd x12, sp, #16\n"
              f"ld1 {{v2.{lane}}}[1], [x12]")
        f.add("st1.v", f"{lane}[1], m", f"add x12, sp, #16\n"
              f"st1 {{v0.{lane}}}[1], [x12]\nldr {lane}2, [sp, #16]")
        f.add("ld1r.v", f"{t}, m", f"str {lane}0, [sp, #16]\n"
              f"add x12, sp, #16\nld1r {{v2.{t}}}, [x12]")
    f.add("smov.v", "w, b[1]", "smov w11, v0.b[1]")
    f.add("fmov.v", "s, w and w, s", "fmov s2, w9\nfmov w11, s2")
    f.add("fmov.v", "d, x and x, d", "fmov d2, x9\nfmov x11, d2")
    f.add("fmov.v", "d, d", "fmov d2, d0")
    for r in "bhsdq":
        for m in ["ldr", "str"]:
            f.add(m + ".v", f"{r}, m", f"str {r}0, [sp, #16]\n"
                  f"ldr {r}2, [sp, #16]")
    for m in ["ldp", "stp"]:
        f.add(m + ".v", "q, q, m",
              "stp q0, q1, [sp, #16]\nldp q2, q4, [sp, #16]")
    f.add("fcsel.v", "d, d, d", "cmp x10, #1\nfcsel d2, d0, d1, hi")
    for m in ["aese", "aesd"]:
        f.add(m + ".v", "16b, 16b", f"mov v2.16b, v1.16b\n"
              f"{m} v2.16b, v0.16b", needs="AES")
    for m in ["aesmc", "aesimc"]:
        f.add(m + ".v", "16b, 16b", f"{m} v2.16b, v0.16b", needs="AES")
    f.add("pmull.v", "1q, 1d, 1d", "pmull v2.1q, v0.1d, v1.1d", needs="PMULL")
    f.add("pmull2.v", "1q, 2d, 2d", "pmull2 v2.1q, v0.2d, v1.2d",
          needs="PMULL")
    for m in ["eor3", "bcax"]:
        f.add(m + ".v", "16b, 16b, 16b, 16b",
              f"{m} v2.16b, v0.16b, v1.16b, v0.16b", needs="SHA3")
    f.add("rax1.v", "2d, 2d, 2d", "rax1 v2.2d, v0.2d, v1.2d", needs="SHA3")
    f.add("xar.v", "2d, 2d, 2d, #7", "xar v2.2d, v0.2d, v1.2d, #7",
          needs="SHA3")
    sve(f)
    f.add("!differs", "one more addition where b is even",
          "and x11, x10, #1\nsub x11, x11, #1\ncbz x11, 1f\n"
          "add x9, x9, #0\n1:")
    f.add("!same", "", "mov x11, #3\nmul x11, x11, x11")

    def function(name, row):
        _, _, _, _, body = row
        # The next one waits for this answer, of which nothing is left.
        if "11" in body:
            then = "and x11, x11, x13\norr x9, x9, x11"
            if "v0" in body or "s2" in body or "d2" in body:
                then += "\nfmov d4, x11\norr v0.16b, v0.16b, v4.16b"
        else:
            then = "and v2.16b, v2.16b, v3.16b\norr v0.16b, v0.16b, v2.16b"
            if "w9" in body or "x9" in body:
                then += "\nfmov x11, d2\norr x9, x9, x11"
        lines = "\n".join([
            "ldr x9, [%0]", "ldr x10, [%0, #64]", "ldr q0, [%0]",
            "ldr q1, [%0, #64]", "movi v3.16b, #0", "mov x13, #0",
            ".rept %d" % TIMES, body, then, ".endr"])
        return c_function(name, lines, '"x9", "x10", "x11", "x12", "x13", '
                          '"v0", "v1", "v2", "v3", "v4", "p0", "cc", "memory"',
                          "sub sp, sp, #64", "add sp, sp, #64")
    return f.rows, function


def c_function(name, lines, clobbers, first, last):
    x86 = "%rsp" in first
    if x86:
        lines = lines.replace("%", "%%").replace("{", "%{") \
            .replace("}", "%}")
        first, last = first.replace("%", "%%"), last.replace("%", "%%")
        given = '"D"(o)'
    else:
        given = '"r"(o)'
    text = "".join('      "%s\\n"\n' % l for l in
                   (first + "\n" + lines + "\n" + last).splitlines() if l)
    return ("static void %s(const Operands *o) {\n  __asm__ volatile(\n%s"
            "      :\n      : %s\n      : %s);\n}\n" %
            (name, text, given, clobbers))


def host():
    m = platform.machine().lower()
    return {"amd64": "x86_64", "aarch64": "arm64"}.get(m, m)


def write(path, arch):
    rows, function = {"x86_64": x86_64, "arm64": arm64}[arch]()
    # The controls first, since nothing counts without them.
    rows.sort(key=lambda r: r[0][0] != "!")
    with open(path, "w") as out:
        out.write("// Written by tools/timing/battery.py.\n"
                  '#include "battery.h"\n\n')
        for i, row in enumerate(rows):
            out.write(function("form%d" % i, row))
        out.write("\nconst Form kForms[] = {\n")
        for i, (key, form, needs, _, _) in enumerate(rows):
            out.write('    {"%s", "%s", "%s", form%d, %d},\n' %
                      (key, form.replace("%", ""), needs, i, TIMES))
        out.write("};\nconst int kFormCount = %d;\n" % len(rows))


def run(path, cc, dit, only):
    with tempfile.TemporaryDirectory() as d:
        write(os.path.join(d, "forms.c"), host())
        exe = os.path.join(d, "timing")
        flags = [] if host() == "x86_64" else \
            ["-march=armv8.4-a+aes+sha3+sve"]
        forms = os.path.join(d, "forms.o")
        # The CPU may lack what the forms need, so timing.c, which asks it,
        # is compiled without.
        subprocess.run([cc, "-O2", "-I", HERE, *flags, "-c", "-o", forms,
                        os.path.join(d, "forms.c")], check=True)
        subprocess.run([cc, "-O2", "-D_GNU_SOURCE", "-I", HERE, "-o", exe,
                        os.path.join(HERE, "timing.c"), forms, "-lm"],
                       check=True)
        with open(path, "w") as out:
            return subprocess.run([exe] + (["--dit"] if dit else []) +
                                  ([only] if only else []),
                                  stdout=out).returncode


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--write")
    p.add_argument("--run")
    p.add_argument("--only", help="one key, for a closer look")
    p.add_argument("--arch", default=host(), choices=["x86_64", "arm64"])
    p.add_argument("--dit", action="store_true",
                   help="with Arm's data-independent timing on")
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    if a.write:
        write(a.write, a.arch)
    if a.run:
        return run(a.run, a.cc, a.dit, a.only)
    return 0


if __name__ == "__main__":
    sys.exit(main())
