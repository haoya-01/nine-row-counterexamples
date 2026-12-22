module

public import Std

/-!
# Counterexamples to Slobodin's Conjecture 3.22.1

The columns form a path and the rows form a cycle of order nine.
The graph distance is the sum of the path distance and cycle distance.
For m = 10j + 8 and j >= 2 we construct a dominating 2-limited broadcast
of cost 16j + 14. This refutes the predicted minimum 16j + 15 without
assuming an optimality theorem. See the README for the source and scope.
-/

@[expose] public section

namespace NineRows

/-- A vertex of the transverse nine-cycle, with arithmetic modulo nine. -/
abbrev Row := Fin 9

/-- The strengths in one column. Zero means silence, one or two the radius. -/
abbrev Col := Row → Fin 3

/-- A broadcast on an open path of columns. A List retains order and labels. -/
abbrev Strip := List Col

/-- Distance along the path, expressed as the sum of two truncated differences. -/
def line (x y : Nat) : Nat := (x - y) + (y - x)

/-- Shortest distance between two rows on the nine-cycle. -/
def ringDist (x y : Row) : Nat :=
  let d := line x.val y.val
  min d (9 - d)

/-- Sum of the nine strengths in a column, counting each transmitter once. -/
def charge (c : Col) : Nat :=
  ((List.finRange 9).map (fun y => (c y).val)).sum

/-- The cost of a broadcast is the sum of all strengths. -/
def cost (w : Strip) : Nat := (w.map charge).sum

/-- Some positive transmitter in this column reaches row y at horizontal distance dx. -/
def hit (c : Col) (dx : Nat) (y : Row) : Prop :=
  ∃ z : Row, 0 < (c z).val ∧ dx + ringDist y z ≤ (c z).val

/-- A vertex in column i and row y hears some transmitter in the strip. -/
def covered (w : Strip) (i : Nat) (y : Row) : Prop :=
  ∃ j : Fin w.length, hit (w.get j) (line i j.val) y

/-- Every vertex in the strip is covered. Overlap is allowed. -/
def dominates (w : Strip) : Prop :=
  ∀ i : Nat, i < w.length → ∀ y : Row, covered w i y

/-- There is a dominating broadcast of length m and cost exactly c. -/
def feasible (m c : Nat) : Prop :=
  ∃ w : Strip, w.length = m ∧ dominates w ∧ cost w = c

/-- Cost c is feasible and no feasible cost is smaller. -/
def minimum (m c : Nat) : Prop :=
  feasible m c ∧ ∀ d, feasible m d → c ≤ d

/-- The ten offsets in the conjectured formula, applied only to remainders modulo ten. -/
def residueCharge : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 11
  | 7 => 13
  | 8 => 15
  | _ => 16

/-- The proposed cost in Slobodin, Section 3.22, for a path of length m in vertices. -/
def proposed (m : Nat) := 16*(m/10) + residueCharge (m%10)

/-- Conjecture 3.22.1 for the cylinder, with its original domain m at least 23. -/
def conjecture3221 : Prop := ∀ m, 23 ≤ m → minimum m (proposed m)

/-- For every integer j at least two, the proposed value is beaten by one unit. -/
theorem infinite_counterexamples (j : Nat) (hj : 2 ≤ j) :
    23 ≤ 10*j+8 ∧ proposed (10*j+8) = 16*j+15 ∧
    feasible (10*j+8) (16*j+14) ∧ ¬ minimum (10*j+8) (proposed (10*j+8)) := by
  sorry

/-- At 28 columns a feasible broadcast costs 46, while the proposed value is 47. -/
theorem at28 : feasible 28 46 ∧ proposed 28 = 47 ∧ ¬ minimum 28 47 := by
  sorry

/-- The conjectured equality fails for the stated family of cylinders. -/
theorem refutation : ¬ conjecture3221 := by
  sorry

end NineRows
