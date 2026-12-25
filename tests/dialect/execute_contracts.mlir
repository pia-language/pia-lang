// RUN: pia-opt --pia-execute-contracts %s 2>&1 | FileCheck %s

// A test build's contracts as code (ADR 0101, section 3): each clause of a
// pia_contract.check is computed at the end of the function, in 128-bit
// integers, and ends in a call of pia_test_clause. This is
//
//   let f (xs : inout mutable [u8]) (i : usize) : unit
//     requires i < len xs && xs.[i] < 9
//     ensures xs.[i] = old xs.[i] + 1
//     ensures forall (j in 0 .. len xs). j <> i ==> xs.[j] = old xs.[j]
//   = xs.[i] <- xs.[i] + 1
//
// and g, whose `half` is a recursive spec function. The tests that run the
// code are tests/std/exec_contracts.pia.

// A clause with no code is left out, and the pass says why.
// CHECK: remark: clause 1 has no code: it quantifies over 'k', which has no bounds a loop can run between

// `old` of a buffer reads a copy made on entry, one for both clauses.
// CHECK-LABEL: func.func @f(
// CHECK-NEXT: %[[OLD:.*]] = pia.snapshot %arg0
// CHECK-NEXT: %[[STATE:.*]] = memref.alloca() : memref<3xi64>
// CHECK-NOT: pia.snapshot
// CHECK: pia.store
// Each read is in bounds, or the clause is undefined.
// CHECK: call @pia$run$flag
// CHECK: scf.if
// CHECK: pia.load %arg0
// CHECK: call @pia$run$flag
// CHECK: scf.if
// CHECK: pia.load %[[OLD]]
// CHECK: call @pia$run$add
// CHECK: %[[V:.*]] = func.call @pia$run$verdict(%{{.*}}, %[[STATE]])
// CHECK: call @pia_test_clause(%{{.*}}, %[[V]]) : (i32, i32) -> ()
// The quantifier is a loop between its guards that stops when it is decided
// or out of steps.
// CHECK: scf.while
// CHECK: call @pia$run$step(%[[STATE]])
// CHECK: scf.condition
// CHECK: call @pia_test_clause

// Only the clause that has code is checked.
// CHECK-LABEL: func.func @g(
// CHECK: call @pia$run$spec$half(%{{.*}}, %{{.*}}) : (i128, memref<3xi64>) -> i128
// CHECK: call @pia_test_clause
// CHECK-NOT: call @pia_test_clause
// CHECK: return

// A row a property drew is discarded unless its requires was computed and
// held, and a failing one is printed (pia_contract.holds and show).
// CHECK-LABEL: func.func @row(
// CHECK: arith.cmpi slt
// CHECK: func.call @pia$run$verdict
// CHECK: scf.yield %false
// CHECK-NOT: @pia_test_clause
// CHECK: call @pia_test_char
// CHECK: scf.for
// CHECK: pia.load %arg1
// CHECK: call @pia_test_int
// CHECK: return

// CHECK: func.func private @pia_test_clause(i32, i32) attributes {pia.c}

// The spec function's code checks its `requires`, and evaluates only the
// branch it takes, so the recursion ends.
// CHECK-LABEL: func.func private @pia$run$spec$half(
// CHECK: call @pia$run$enter
// CHECK: arith.cmpi sge
// CHECK: call @pia$run$flag
// CHECK: arith.cmpi sle
// CHECK: } else {
// CHECK: call @pia$run$spec$half
// CHECK: call @pia$run$leave

!usize = !pia.int<0, 18446744073709551615>
module {
  func.func @f(%arg0: !pia.slice<!pia.int<0, 255>> {pia.modifiers = "inout mutable"}, %arg1: !usize) {
    %0 = pia.len %arg0 : !pia.slice<!pia.int<0, 255>>
    %1 = pia.from_index %0 : !usize
    %2 = pia.cmp lt %arg1, %1 : !usize, !usize
    %3 = pia.to_index %arg1 : !usize
    %4 = pia.load %arg0[%3] : !pia.slice<!pia.int<0, 255>> 
    %5 = pia.constant 9 : !pia.int<0, 255>
    %6 = pia.cmp lt %4, %5 : <0, 255>, <0, 255>
    %7 = arith.andi %2, %6 : i1
    pia_contract.requires %7
    %8 = pia.to_index %arg1 : !usize
    %9 = pia.to_index %arg1 : !usize
    %10 = pia.load %arg0[%9] : !pia.slice<!pia.int<0, 255>> 
    %11 = pia.constant 1 : !pia.int<0, 255>
    %12 = pia.add %10, %11 : <0, 255>, <0, 255> -> <0, 255>
    pia.store %12, %arg0[%8] : !pia.slice<!pia.int<0, 255>> 
    %13 = pia.to_index %arg1 : !usize
    %14 = pia.load %arg0[%13] : !pia.slice<!pia.int<0, 255>> 
    %15 = pia.to_index %arg1 : !usize
    %16 = pia.load %arg0[%15] : !pia.slice<!pia.int<0, 255>> 
    %17 = pia_contract.old %16 : !pia.int<0, 255>
    %18 = pia.constant 1 : !pia.int<0, 255>
    %19 = pia.add %17, %18 : <0, 255>, <0, 255> -> <0, 255>
    %20 = pia.cmp eq %14, %19 : <0, 255>, <0, 255>
    pia_contract.check %20
    %21 = pia.len %arg0 : !pia.slice<!pia.int<0, 255>>
    %22 = pia.from_index %21 : !usize
    %23 = pia.constant 0 : !usize
    %24 = pia_contract.forall {
    ^bb0(%arg2: !usize):
      %25 = pia.cmp ne %arg2, %arg1 : !usize, !usize
      %26 = pia.to_index %arg2 : !usize
      %27 = pia.load %arg0[%26] : !pia.slice<!pia.int<0, 255>> 
      %28 = pia.to_index %arg2 : !usize
      %29 = pia.load %arg0[%28] : !pia.slice<!pia.int<0, 255>> 
      %30 = pia_contract.old %29 : !pia.int<0, 255>
      %31 = pia.cmp eq %27, %30 : <0, 255>, <0, 255>
      %true = arith.constant true
      %32 = arith.xori %25, %true : i1
      %33 = arith.ori %32, %31 : i1
      %34 = pia.cmp le %23, %arg2 : !usize, !usize
      %35 = pia.cmp lt %arg2, %22 : !usize, !usize
      %36 = arith.andi %34, %35 : i1
      %true_0 = arith.constant true
      %37 = arith.xori %36, %true_0 : i1
      %38 = arith.ori %37, %33 : i1
      pia_contract.yield %38
    } {pia.binder = "j"}
    pia_contract.check %24
    return
  }
  func.func @half(%arg0: !pia.integer) -> !pia.integer attributes {pia.spec} {
    %0 = pia.exact.constant "0" : !pia.integer
    %1 = pia.exact.cmp ge %arg0, %0 : !pia.integer
    pia_contract.requires %1
    pia_contract.decreases %arg0 : !pia.integer
    %2 = pia.exact.constant "1" : !pia.integer
    %3 = pia.exact.cmp le %arg0, %2 : !pia.integer
    %4 = scf.if %3 -> (!pia.integer) {
      %5 = pia.exact.constant "0" : !pia.integer
      scf.yield %5 : !pia.integer
    } else {
      %5 = pia.exact.constant "2" : !pia.integer
      %6 = pia.exact.sub %arg0, %5 : !pia.integer
      %7 = func.call @half(%6) : (!pia.integer) -> !pia.integer
      %8 = pia.exact.constant "1" : !pia.integer
      %9 = pia.exact.add %8, %7 : !pia.integer
      scf.yield %9 : !pia.integer
    }
    return %4 : !pia.integer
  }
  func.func @g(%arg0: !pia.int<0, 255>) -> !pia.int<0, 255> {
    %0 = pia.constant 1 : !pia.int<0, 255>
    %1 = pia.shr %arg0, %0 : <0, 255>, <0, 255> -> <0, 255>
    %2 = pia.exact.convert %arg0 : !pia.int<0, 255> -> !pia.integer
    %3 = call @half(%2) {pia.in_contract} : (!pia.integer) -> !pia.integer
    %4 = pia.exact.convert %1 : !pia.int<0, 255> -> !pia.integer
    %5 = pia.exact.cmp eq %4, %3 : !pia.integer
    %6 = pia_contract.forall {
    ^bb0(%arg1: !pia.integer):
      %8 = pia.exact.convert %arg0 : !pia.int<0, 255> -> !pia.integer
      %9 = pia.exact.cmp gt %arg1, %8 : !pia.integer
      %10 = pia.exact.convert %1 : !pia.int<0, 255> -> !pia.integer
      %11 = pia.exact.cmp gt %arg1, %10 : !pia.integer
      %true = arith.constant true
      %12 = arith.xori %9, %true : i1
      %13 = arith.ori %12, %11 : i1
      pia_contract.yield %13
    } {pia.binder = "k"}
    %7 = arith.andi %5, %6 : i1
    pia_contract.check %7
    return %1 : !pia.int<0, 255>
  }
  func.func @row(%arg0: !pia.int<0, 255>, %arg1: !pia.slice<!pia.int<0, 255>>) -> i1 {
    %0 = pia.constant 9 : !pia.int<0, 255>
    %1 = pia.cmp lt %arg0, %0 : <0, 255>, <0, 255>
    %2 = pia_contract.holds %1
    pia_contract.show "xs", %arg1 : !pia.slice<!pia.int<0, 255>> as !pia.slice<!pia.int<0, 255>>
    return %2 : i1
  }
}
