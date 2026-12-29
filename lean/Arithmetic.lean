namespace ScalarChecks

def fac : Nat → Int
  | 0 => 1
  | n + 1 => (n + 1 : Int) * fac n

def gg : Nat → Nat → Int
  | 0, 4 => 1
  | 4, 0 => 1
  | 1, 1 => 1
  | 1, 5 => 1
  | 5, 1 => 1
  | 5, 5 => 1
  | _, _ => 0

def ent (n : Int) (i j k l : Nat) : Int :=
  (match Nat.beq (i + j) (k + l) with | true => 46000000 * fac (i + j) * fac (10 - (i + j)) | false => 0) + 28800 * n * (gg i j * gg k l)

def pt (n : Int) (a b : Nat × Nat) : Int := ent n a.1 b.2 b.1 a.2

def sw (a : Nat × Nat) : Nat × Nat := (a.2, a.1)

def pairsLe : List (Nat × Nat) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5),(4,4),(4,5),(5,5)]

def pairsLt : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def even (n : Int) : List (List Int) :=
  pairsLe.map fun a => pairsLe.map fun b => pt n a b + pt n a (sw b) + pt n (sw a) b + pt n (sw a) (sw b)

def odd (n : Int) : List (List Int) :=
  pairsLt.map fun a => pairsLt.map fun b => pt n a b - pt n a (sw b) - pt n (sw a) b + pt n (sw a) (sw b)

def step (p : Int) (r : List Int) (row : List Int) : List Int :=
  match r with
  | [] => []
  | d :: rs =>
    match row with
    | [] => []
    | f :: ts => List.zipWith (fun a b => (b * d - f * a) / p) rs ts

def minors (n : Nat) (p : Int) (m : List (List Int)) : List Int :=
  match n with
  | 0 => []
  | n + 1 =>
    match m with
    | [] => []
    | r :: rows => (r.headD 0) :: minors n (r.headD 0) (rows.map (step p r))

def pos1 (a : Int) : Bool :=
  match a with
  | Int.ofNat n => Nat.ble 1 n
  | Int.negSucc _ => false

def pos : List Int → Bool
  | [] => true
  | a :: l => pos1 a && pos l

theorem ppt_below_gradeC : pos (minors 21 1 (even 5389329)) = true ∧ pos (minors 15 1 (odd 5389329)) = true := by decide +kernel

theorem ppt_above_gradeC : (pos (minors 21 1 (even 5389331)) && pos (minors 15 1 (odd 5389331))) = false := by decide +kernel

theorem barrier_constants_gradeC : (5 * 5 + 1 + 2 * (1 * 5) + 2 * (5 * 1) : Int) = 46 ∧ 2 * (fac 5 * fac 5) * 1386 = fac 11
    ∧ (1386 * 8 : Int) = 77 * 144 ∧ (5389331 * 8 : Int) < 77 * 1000000 := by decide

theorem displacement_gradeC : (let d := fun i j => gg i (j + 1) - gg (i + 1) j; d 0 1 * d 3 4 - d 0 3 * d 1 4 + d 0 4 * d 1 3) = -1
    ∧ (∀ j ∈ List.range 5, gg 2 (j + 1) - gg 3 j = 0) := by decide

theorem pfaffian_alone_gradeC : (let h := fun i j : Nat => (match i, j with | 1, 1 => (1 : Int) | 4, 4 => -1 | _, _ => 0)
    let d := fun i j => h i (j + 1) - h (i + 1) j; (d 0 1 * d 3 4 - d 0 3 * d 1 4 + d 0 4 * d 1 3)) = -1 := by decide

theorem inertia_gradeC : (∀ p ∈ List.range 5, ∀ q ∈ List.range 5, p + q ≤ 5 → 2 * (9 * p * q) ≤ 9 * ((p + 1) * (q + 1)))
    ∧ 9 * 64 < 2 * (17 * 17) := by decide

theorem shift_gradeC : (17 - 8) * 25 = 9 * (17 + 8) ∧ (9 * 5 - 34 : Int) = 11 := by decide

theorem printed_step_fails_gradeC : (1 * (1 + 2 * 1) + 4 * (1 + 2 * 0) : Int) = 7 ∧ (7 : Int) < (2 + 2 * 1 + 2 * 0) * 2 := by decide

theorem root_window_gradeC : 94339811 * 94339811 < 89 * (10000000 * 10000000) ∧ 89 * (10000000 * 10000000) < 94339812 * 94339812
    ∧ 9 * 14670 * 10 + 2 * 94339812 < 190000000 ∧ 190000000 < 9 * 14671 * 10 + 2 * 94339811 := by decide

theorem second_root_gradeC : 33 < 6 * 6 ∧ 6 * 6 < 51 - 6 := by decide

theorem pfaffian_witness_gradeC : (9 * 11 - 16 - 8 - 0 - 16 - 64 : Int) = -5 := by decide

end ScalarChecks

#print axioms ScalarChecks.ppt_below_gradeC
#print axioms ScalarChecks.ppt_above_gradeC
#print axioms ScalarChecks.barrier_constants_gradeC
#print axioms ScalarChecks.displacement_gradeC
#print axioms ScalarChecks.pfaffian_alone_gradeC
#print axioms ScalarChecks.inertia_gradeC
#print axioms ScalarChecks.shift_gradeC
#print axioms ScalarChecks.printed_step_fails_gradeC
#print axioms ScalarChecks.root_window_gradeC
#print axioms ScalarChecks.second_root_gradeC
#print axioms ScalarChecks.pfaffian_witness_gradeC
