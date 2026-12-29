namespace AxisChecks

theorem arith_two_kappa_gap (k : Nat) : 2 * (2 * k + 1) + 3 = 4 * k + 5 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 4) ih

theorem arith_three_kappa_gap (k : Nat) : 3 * (2 * k + 3) = 6 * k + 9 ∧ 4 * k + 9 ≤ 6 * k + 9 := by
  constructor
  · induction k with
    | zero => rfl
    | succ k ih => exact congrArg (· + 6) ih
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right k (by decide)) 9

theorem arith_block_table :
    (94 + 203 + 203 = (500 : Int) ∧ 203 + 198 + 99 = (500 : Int)) ∧
    (94 * 2 - 203 - 203 = -(109 : Int) * 2 ∧ 203 * 2 - 198 - 99 = -(109 : Int) * (-1)) ∧
    (198 - 99 = (99 : Int)) := by decide

theorem arith_disc : (36 * 94 * 198 - 16 * 203 * 203) * 15625 = (668 : Int) * (500 * 500) := by decide

theorem arith_constants : 109 * 4 * 750 = 109 * (500 * 6) ∧ (109 * 7 - 750) * 5250 = 13 * (750 * 7) ∧
    ((109 * 6 - 750 : Int) * 375 = -8 * (750 * 6)) ∧ (4 * 750 - 109 * 25) * 750 = 11 * (25 * 750) ∧ 333 * 6 < 2000 := by decide

theorem arith_axis_length : 3 * (2 * 2) + 3 * (2 * 2) + 1 = 5 * 5 := by decide

theorem arith_fixed_section : (2 * (4 * 4) * (7 * 7) - 3 * (4 * 4) * (5 * 5)) * 1225 = 184 * (2 * (5 * 5) * (7 * 7)) := by decide

theorem arith_pentagon_root : (-3 : Int) * (-3) + 2 * (-3) - 4 < 0 ∧ 2 * 3 > 2 * (2 : Int) := by decide

end AxisChecks

#print axioms AxisChecks.arith_two_kappa_gap
#print axioms AxisChecks.arith_three_kappa_gap
#print axioms AxisChecks.arith_block_table
#print axioms AxisChecks.arith_disc
#print axioms AxisChecks.arith_constants
#print axioms AxisChecks.arith_axis_length
#print axioms AxisChecks.arith_fixed_section
#print axioms AxisChecks.arith_pentagon_root
