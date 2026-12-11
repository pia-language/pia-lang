# Vendored files

From github.com/pq-code-package/mldsa-native at tag v2.1.0 (c9999d77599a9f0f0281ad745ad59a83f177b22c): `mldsa/mldsa_native.c`, `mldsa/mldsa_native.h` and `mldsa/src` without its `native/` backends, unmodified. `pia_mldsa_config.h` is Pia's own.

To check: fetch that commit and compare each file's SHA-256 with this list (`sha256sum -c` reads it after the fence).

```
22f7173776d0a36d3f13ec1f45d51e0502e67d17e384bddf39690d833974ff93  ./LICENSE
4068b5075214d7a38e5c35571029c3f8b5a97b966feb7928db459807c944db3b  ./mldsa_native.c
de1695f253c4ebfc662c05a569853e9ee0da981796fcae6503fe118855be50f1  ./mldsa_native.h
489dd378c2931ec2218476afcfc43c90446d6b9ad685138df6392d699dfb4c11  ./src/capability.h
1f0054f5ed70d0b2251f1c141c680fe8453f1d70e694304ba6890bf7d5205327  ./src/cbmc.h
0cd798cbd506d8e4ccc13ce554ecbcb2fd0ef8f58cd53337bff5bfe95390c317  ./src/common.h
f5666ecd1268e1c9dd79fb80edc1e77231014375f1332e0aa25cb06f045cce73  ./src/context.h
5d5641f89ee92f8d33f4489b7746ca20d4226cf6ecfcc9895bf644d4bc8871e5  ./src/ct.c
706be081c657b742247b25588b6eb75f399f73b84b33ef20179ceeb721731078  ./src/ct.h
c115888faf009aecaca3de0b3b726a9e410bb122d87f849836e48cde6f824d0e  ./src/debug.c
4effd0eef9b63bdf434369b69ec5d14293ad7d22031b4f5ba237c69ce2fda383  ./src/debug.h
b8984253addafa72a0a127abbc80007509a36f23e63472d3ca54bed1d6e08d85  ./src/fips202/fips202.c
e8eee02469e0fce1c1fef90b1ba60223875bf3492ec10368ccba687409a09180  ./src/fips202/fips202.h
9c3f07deeee40277df068a7a6e28b57df7ea7fc9efefc400c6279f3781620f82  ./src/fips202/fips202x4.c
dc0a3bb0664ea664147df7f4ada4354114627f0fdbbe72981216c59387071a13  ./src/fips202/fips202x4.h
52b5134e53054d0e4dda93a48471d2d72cffc4b048f918450ac63b613e736328  ./src/fips202/keccakf1600.c
0b8b54a10be173d712d29ac806acb73924b38b4d06c68d35b1dde06a08ed005c  ./src/fips202/keccakf1600.h
4c8bc6ab86d18aca4a3a7449c5888e9e61cfe73c4cece48658ab9adcb7ee73e6  ./src/packing.c
85975730fb38c9addb54ccc2a4c20819841775882714eff77cfae6d862d01937  ./src/packing.h
49dfc527f3690ac2d8194b0ac5f1bfe7b84883e5e5f4a8296c853146a99f74e8  ./src/params.h
7359b764be9e4110cf03da46c9a0ee32f9db2a11aa31945cee7f5dafed74e66c  ./src/poly.c
f7fa1acaffdc900e7890f76ff7dde6d94d049500c59795f69a9a51f9db40bda9  ./src/poly.h
553018310128b9991cfb3762185dac345b952d2c2df474b8784a84dd1940dda0  ./src/poly_kl.c
d1a9b1c2fcfced59a3c9c0648d9bc5836af3db51eb4527408ea6bacf4104c3ba  ./src/poly_kl.h
76e5cdc70d90cd01f89452b271fb79e584e48c6cfa9dd508a714dfc88813cd96  ./src/polyvec.c
0846e06b9136a556b112c67fba01fc4a54f21b408906fdc53e49144b450ea7e6  ./src/polyvec.h
899c813ab95aad3b16d3fdbc27e4fc6f8fca96b88e0c1bc037aa383455fb47d7  ./src/polyvec_lazy.c
6a8f115a0eff704290cfa41356af3778d2f74068d86be92b3837c6a96babc0e0  ./src/polyvec_lazy.h
b8ccb9a34818d8e1cd0cfea9b24829ab9949cb88c20ed0648459c5c7d36aa492  ./src/randombytes.h
f6ecb9f47d4038990b3d57e721e1f9f17fa9f3606cbb49cfa51f5620b7713008  ./src/reduce.h
2fc8dd6f1ce513104287255e35a6087b2d17d2d8a9327eb1791e874c86f5a206  ./src/rounding.h
c8074008df2444faf19ffb2760c61e5345a8cf29632b006738b9f1d96906c313  ./src/sign.c
68275d4b8e0098329041db214d14112f126466c71dc7ecc4695cdd274c9b3185  ./src/sign.h
4ed2df211b960a747e29aec04055100470def1ae8c481feb203c27fbc61a0b70  ./src/symmetric.h
ff71471faba571ddc4fba29231b09011e351fd03d4a2131ec76bbfe9afd9e28a  ./src/sys.h
f27b371b78b05875d22e9b98f541f265c5f9358c3ece72dc91137114556d45ee  ./src/zetas.inc
```
