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

instance (c : Col) (dx : Nat) (y : Row) : Decidable (hit c dx y) := by
  unfold hit
  infer_instance

instance (w : Strip) (i : Nat) (y : Row) : Decidable (covered w i y) := by
  unfold covered
  infer_instance

theorem cost_append (v w : Strip) : cost (v ++ w) = cost v + cost w := by
  simp [cost]

theorem covered_append {w : Strip} {i : Nat} {y : Row} (h : covered w i y) (v : Strip) :
    covered (w ++ v) i y := by
  obtain ⟨⟨j,hj⟩, hx⟩ := h
  refine ⟨⟨j, by simp; omega⟩, ?_⟩
  simpa [List.get_eq_getElem, List.getElem_append_left hj] using hx

theorem covered_prepend {w : Strip} {i : Nat} {y : Row} (h : covered w i y) (v : Strip) :
    covered (v ++ w) (v.length+i) y := by
  obtain ⟨⟨j,hj⟩, hx⟩ := h
  refine ⟨⟨v.length+j, by simp; omega⟩, ?_⟩
  have hv : v.length ≤ v.length + j := by omega
  simpa [List.get_eq_getElem, List.getElem_append_right hv, line, Nat.add_sub_add_left] using hx

def blank : Col := fun _ => 0
def single (x : Row) : Col := fun z => if z = x then 1 else 0
def double (x : Row) : Col := fun z => if z = x then 2 else 0
def twins (x : Row) : Col := fun z => if z = x + 3 ∨ z = x + 6 then 2 else 0
def jump (x : Row) (b : Bool) : Row := if b then x + 4 else x + 5

def left (x : Row) : Strip := [single x, twins x, blank, double x]
def block (x : Row) : Strip := [double x, blank, twins x, blank, double x]
def right (x : Row) : Strip := [double x, blank, twins x, single x]
def start (x : Row) : Strip := [double x, blank, twins x]

theorem charges : ∀ x : Row, cost (left x) = 7 ∧ cost (block x) = 8 ∧ cost (right x) = 7 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem tail_window : ∀ (x : Row) (i : Fin 4), 1 ≤ i.val →
    ∀ y : Row, covered (right x) i.val y := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem block_window : ∀ (x : Row) (b : Bool) (i : Fin 6), 1 ≤ i.val →
    ∀ y : Row, covered (block x ++ start (jump x b)) i.val y := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem left_window : ∀ (x : Row) (b : Bool) (i : Fin 5),
    ∀ y : Row, covered (left x ++ start (jump x b)) i.val y := by
  decide +kernel

def tail (x : Row) : List Bool → Strip
  | [] => right x
  | b :: bs => block x ++ tail (jump x b) bs

def family (x : Row) (b : Bool) (bs : List Bool) : Strip :=
  left x ++ tail (jump x b) bs

theorem tail_shape (x : Row) (bs : List Bool) :
    ∃ v : Strip, tail x bs = start x ++ v := by
  cases bs with
  | nil => exact ⟨[single x], rfl⟩
  | cons b bs => exact ⟨blank :: double x :: tail (jump x b) bs, rfl⟩

theorem tail_valid (x : Row) (bs : List Bool) :
    ∀ i, 1 ≤ i → i < (tail x bs).length → ∀ y, covered (tail x bs) i y := by
  induction bs generalizing x with
  | nil =>
    intro i lo hi y
    exact tail_window x ⟨i,by simpa [tail, right] using hi⟩ lo y
  | cons b bs ih =>
    intro i lo hi y
    rw [tail] at hi ⊢
    by_cases small : i ≤ 5
    · obtain ⟨v,hv⟩ := tail_shape (jump x b) bs
      rw [hv, ← List.append_assoc]
      exact covered_append (block_window x b ⟨i, by omega⟩ lo y) v
    · have len : (block x).length = 5 := rfl
      rw [List.length_append] at hi
      have later := ih (jump x b) (i-5) (by omega) (by omega) y
      have ext := covered_prepend later (block x)
      rw [show (block x).length + (i-5) = i by omega] at ext
      exact ext

theorem family_valid (x : Row) (b : Bool) (bs : List Bool) :
    dominates (family x b bs) := by
  intro i hi y
  unfold family at hi ⊢
  by_cases small : i ≤ 4
  · obtain ⟨v,hv⟩ := tail_shape (jump x b) bs
    rw [hv, ← List.append_assoc]
    exact covered_append (left_window x b ⟨i,by omega⟩ y) v
  · have len : (left x).length = 4 := rfl
    rw [List.length_append] at hi
    have later := tail_valid (jump x b) bs (i-4) (by omega) (by omega) y
    have ext := covered_prepend later (left x)
    rw [show (left x).length + (i-4) = i by omega] at ext
    exact ext

theorem tail_stats (x : Row) (bs : List Bool) :
    (tail x bs).length = 5 * bs.length + 4 ∧ cost (tail x bs) = 8 * bs.length + 7 := by
  induction bs generalizing x with
  | nil => exact ⟨rfl,(charges x).2.2⟩
  | cons b bs ih =>
    rw [tail, List.length_append, cost_append, List.length_cons]
    have len : (block x).length = 5 := rfl
    have c := (charges x).2.1
    have h := ih (jump x b)
    omega

theorem family_stats (x : Row) (b : Bool) (bs : List Bool) :
    (family x b bs).length = 5 * bs.length + 8 ∧
    cost (family x b bs) = 8 * bs.length + 14 := by
  unfold family
  rw [List.length_append, cost_append]
  have len : (left x).length = 4 := rfl
  have c := (charges x).1
  have h := tail_stats (jump x b) bs
  omega

def bits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, i => (decide (i % 2 = 1)) :: bits n (i/2)

theorem bits_length (n i : Nat) : (bits n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [bits, ih]

/-- For every integer j at least two, the proposed value is beaten by one unit. -/
theorem infinite_counterexamples (j : Nat) (hj : 2 ≤ j) :
    23 ≤ 10*j+8 ∧ proposed (10*j+8) = 16*j+15 ∧
    feasible (10*j+8) (16*j+14) ∧ ¬ minimum (10*j+8) (proposed (10*j+8)) := by
  have bound : proposed (10*j+8) = 16*j+15 := by
    unfold proposed
    rw [show (10*j+8)/10=j by omega, show (10*j+8)%10=8 by omega]
    rfl
  have existsCover : feasible (10*j+8) (16*j+14) := by
    let w := family 0 true (bits (2*j) 0)
    have h := family_stats 0 true (bits (2*j) 0)
    rw [bits_length] at h
    refine ⟨w, ?_, family_valid _ _ _, ?_⟩ <;> unfold w <;> omega
  refine ⟨by omega,bound,existsCover,?_⟩
  intro h
  have := h.2 _ existsCover
  omega

/-- At 28 columns a feasible broadcast costs 46, while the proposed value is 47. -/
theorem at28 : feasible 28 46 ∧ proposed 28 = 47 ∧ ¬ minimum 28 47 := by
  have h := infinite_counterexamples 2 (by decide)
  exact ⟨h.2.2.1,rfl,h.2.2.2⟩

/-- The conjectured equality fails for the stated family of cylinders. -/
theorem refutation : ¬ conjecture3221 := by
  intro h
  exact at28.2.2 (h 28 (by decide))

end NineRows
