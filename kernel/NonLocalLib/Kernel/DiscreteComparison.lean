module

public import NonLocalLib.Kernel.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison on a finite free region with summable jump rows

A node may have infinitely many neighbors. The finite set consists only of
the unknowns. We extend its data by zero before applying the operator. This
makes every test function in the comparison principle admissible. A strictly
positive barrier suffices even for a diagonal term of unspecified sign.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Kernel.DiscreteComparison

variable {X J : Type*}

/-- Row of weighted differences in the positive sign convention. -/
def jump (w : X → J → ℝ) (next : X → J → X) (u : X → ℝ) (x : X) (j : J) : ℝ :=
  w x j * (u x - u (next x j))

/-- The diagonal term is separated from the jump weights. -/
def op (w : X → J → ℝ) (next : X → J → X) (q u : X → ℝ) (x : X) : ℝ :=
  q x * u x + ∑' j, jump w next u x j

variable {w : X → J → ℝ} {next : X → J → X} {q u v : X → ℝ} {x : X}

theorem summableJump (hw : Summable (w x)) {B : ℝ} (hu : ∀ y, |u y| ≤ B) :
    Summable (jump w next u x) := by
  apply Summable.of_norm_bounded (hw.abs.mul_right (B + B))
  intro j
  rw [jump, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hu _) (hu _)))
    (abs_nonneg _)

theorem op_sub (hu : Summable (jump w next u x)) (hv : Summable (jump w next v x)) :
    op w next q (fun y => u y - v y) x = op w next q u x - op w next q v x := by
  have h : jump w next (fun y => u y - v y) x = fun j =>
      jump w next u x j - jump w next v x j := by
    funext j
    simp only [jump]
    ring
  rw [op, op, op, h, hu.tsum_sub hv]
  ring

variable [DecidableEq X] {s : Finset X}

/-- Zero exterior values for a grid function specified on the free nodes. -/
def extend (s : Finset X) (u : X → ℝ) (x : X) : ℝ := if x ∈ s then u x else 0

theorem extend_eq (h : ∀ x ∉ s, u x = 0) : extend s u = u := by
  funext x
  by_cases hx : x ∈ s
  · simp [extend, hx]
  · simp [extend, hx, h x hx]

theorem summableExtend (hw : Summable (w x)) (u : X → ℝ) (s : Finset X) :
    Summable (jump w next (extend s u) x) := by
  apply summableJump hw (B := ∑ y ∈ s, |u y|)
  intro y
  by_cases hy : y ∈ s
  · rw [extend, ite_eq_left hy]
    exact Finset.single_le_sum (fun i _ => abs_nonneg (u i)) hy
  · rw [extend, ite_eq_right hy, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Setting nonnegative exterior data to zero can only increase the
operator at a free node. -/
theorem op_le_extend (hx : x ∈ s) (hw : Summable (w x)) (hpos : ∀ j, 0 ≤ w x j)
    (hu : Summable (jump w next u x)) (he : ∀ y ∉ s, 0 ≤ u y) :
    op w next q u x ≤ op w next q (extend s u) x := by
  unfold op
  rw [show extend s u x = u x by simp [extend, hx]]
  apply add_le_add (le_refl _)
  refine Summable.tsum_le_tsum ?_ hu (summableExtend hw _ _)
  intro j
  simp only [jump, extend, ite_eq_left hx]
  apply mul_le_mul_of_nonneg_left _ (hpos j)
  apply sub_le_sub_left
  split
  · exact le_refl _
  · exact he _ (by assumption)

def restricted (s : Finset X) (w : X → J → ℝ) (next : X → J → X)
    (q u : X → ℝ) : X → ℝ := op w next q (extend s u)

theorem restricted_scale (s : Finset X) (w : X → J → ℝ) (next : X → J → X)
    (q u : X → ℝ) (a : ℝ) (x : X) :
    restricted s w next q (fun y => a * u y) x = a * restricted s w next q u x := by
  have he : extend s (fun y => a * u y) = fun y => a * extend s u y := by
    funext y
    simp [extend, mul_ite]
  have hj : jump w next (fun y => a * extend s u y) x =
      fun j => a * jump w next (extend s u) x j := by
    funext j
    simp only [jump]
    ring
  rw [restricted, restricted, op, op, he, hj, tsum_mul_left]
  ring

variable {b : X → ℝ}

/-- At a positive maximum of (u-v)/b, the weighted jump of u-v dominates
that of the corresponding multiple of b. This avoids a separate connectivity
hypothesis and allows nonconstant positive barriers. -/
theorem compare (hw : ∀ x ∈ s, Summable (w x)) (hpos : ∀ x ∈ s, ∀ j, 0 ≤ w x j)
    (hb : ∀ x ∈ s, 0 < b x) (hstrict : ∀ x ∈ s, 0 < restricted s w next q b x)
    (u v : X → ℝ) (hL : ∀ x ∈ s, restricted s w next q u x ≤ restricted s w next q v x)
    (hE : ∀ x ∉ s, u x ≤ v x) : u ≤ v := by
  intro x
  by_contra! hx
  have hxs : x ∈ s := by
    by_contra hn
    exact hx.not_ge (hE x hn)
  obtain ⟨z, hz, hmax⟩ := s.exists_max_image (fun y => (u y - v y) / b y) ⟨x, hxs⟩
  let a := (u z - v z) / b z
  have ha : 0 < a := (div_pos (sub_pos.mpr hx) (hb x hxs)).trans_le (hmax x hxs)
  have heq : extend s u z - extend s v z = a * extend s b z := by
    simp only [extend, ite_eq_left hz, a, div_mul_cancel₀ _ (hb z hz).ne']
  have hdom (y : X) : extend s u y - extend s v y ≤ a * extend s b y := by
    by_cases hy : y ∈ s
    · simp only [extend, ite_eq_left hy]
      exact (div_le_iff₀ (hb y hy)).mp (hmax y hy)
    · simp [extend, hy]
  have jump_bound :
      a * (∑' j, jump w next (extend s b) z j) ≤
        (∑' j, jump w next (extend s u) z j) - ∑' j, jump w next (extend s v) z j := by
    have hs (f : X → ℝ) : Summable (jump w next (extend s f) z) := summableExtend (hw z hz) _ _
    rw [← tsum_mul_left, ← (hs u).tsum_sub (hs v)]
    refine Summable.tsum_le_tsum ?_ ((hs b).mul_left a) ((hs u).sub (hs v))
    intro j
    simp only [jump]
    rw [← mul_sub, mul_left_comm a]
    apply mul_le_mul_of_nonneg_left _ (hpos z hz j)
    linarith only [heq, hdom (next z j)]
  have hdiag : q z * extend s u z - q z * extend s v z = a * (q z * extend s b z) := by
    rw [← mul_sub, heq, mul_left_comm]
  have hp := mul_pos ha (hstrict z hz)
  have hl := hL z hz
  unfold restricted op at hp hl
  linarith only [hp, hl, hdiag, jump_bound]

/-- Error transfer for homogeneous exterior differences. Infinite tails
are kept in the operator. Only the set of unknowns is finite. -/
theorem errorBound (hw : ∀ x ∈ s, Summable (w x)) (hpos : ∀ x ∈ s, ∀ j, 0 ≤ w x j)
    {R C : ℝ} (hR : 0 ≤ R) (hb : ∀ x ∈ s, 0 < b x) (hc : ∀ x ∈ s, b x ≤ C)
    (hB : ∀ x ∈ s, 1 ≤ restricted s w next q b x)
    (he : ∀ x ∉ s, u x = 0) (hres : ∀ x ∈ s, |op w next q u x| ≤ R) :
    ∀ x ∈ s, |u x| ≤ C * R := by
  let L := restricted s w next q
  have hext : extend s (extend s b) = extend s b :=
    extend_eq (fun y hy => by simp [extend, hy])
  have hB' (x) (hx : x ∈ s) : 1 ≤ L (extend s b) x := by
    simpa only [L, restricted, hext] using hB x hx
  apply Boundary.barrier_bound L u (extend s b) hR (s : Set X)
    (compare hw hpos hb (fun x hx => zero_lt_one.trans_le (hB x hx)))
  · intro x hx
    simp [extend, show x ∉ s from hx, he x hx]
  · exact restricted_scale _ _ _ _ _
  · intro x hx
    have hu : L u x = op w next q u x := by unfold L restricted; rw [extend_eq he]
    rw [hu]
    exact (hres x hx).trans (le_mul_of_one_le_right hR (hB' x hx))
  · intro x hx
    simpa [extend, show x ∈ s from hx] using hc x hx

end NonLocalLib.Kernel.DiscreteComparison
