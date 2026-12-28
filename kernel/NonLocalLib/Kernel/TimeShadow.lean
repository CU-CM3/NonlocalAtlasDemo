module

public import NonLocalLib.Kernel.JumpGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From cell splits to a local Skorokhod time change

For two paths whose sampled values are close, interpolate the chosen
time marks in each cell. The time displacement is at most two mesh
widths. Spatial errors add across the two split approximations.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

/-- Uniform closeness on a compact time window after an increasing
homeomorphism of the half-line fixing its origin. Extending the
homeomorphism to negative times changes no condition. -/
def Near (T ε : ℝ) (x y : ℝ → E) :=
  ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ∀ u ∈ Icc (0:ℝ) T,
    |τ u-u| ≤ ε ∧ dist (x u) (y (τ u)) ≤ ε

/-- Local J1 closed sets on the nonnegative half-line. Paths are
extended constantly to the left of zero. Only nonnegative times
are compared, and the approximating paths may have arbitrary tails. -/
def ClosedJ (C : Set (ℝ → E)) :=
  ∀ x, IsCadlag x → (∀ T > 0, ∀ ε > 0, ∃ y ∈ C, Near T ε x y) → x ∈ C

theorem bracket {u : ℝ} (hs : s 0 ≤ u) (ht : u < s n) :
    ∃ i < n, u ∈ Ico (s i) (s (i+1)) := by
  induction n with
  | zero => exact (ht.not_ge hs).elim
  | succ n ih =>
    rcases le_or_gt (s n) u with h|h
    · exact ⟨n,Nat.lt_succ_self _,h,ht⟩
    obtain ⟨i,hi,hi'⟩ := ih h
    exact ⟨i,Nat.lt_succ_of_lt hi,hi'⟩

theorem match_marks (hx : Marks x a h n s) (hy : Marks y b h n t)
    (hv : ∀ i < n, dist (x (tick h i)) (y (tick h i)) ≤ c)
    (ht : T < tick h n-h) (hu : 2*h ≤ ε) (he : a+c+b ≤ ε) :
    Near T ε x y := by
  obtain ⟨τ,hτ,heq⟩ := interpolate hx.zero hy.zero hx.step hy.step
  refine ⟨τ,hτ,?_⟩
  intro u h
  obtain ⟨i,hi,hi'⟩ := bracket (hx.zero.trans_le h.1)
    (h.2.trans_lt (ht.trans_le (hx.bound _ le_rfl).1))
  have hj : i+1 ≤ n := hi
  have hk : τ u ∈ Ico (t i) (t (i+1)) := by
    rw [← heq _ hi.le,← heq _ hj]
    exact ⟨τ.monotone hi'.1,τ.strictMono hi'.2⟩
  constructor
  · have hx₁ := (hx.bound i hi.le).1.trans hi'.1
    have hx₂ := hi'.2.trans_le (hx.bound _ hj).2
    have hy₁ := (hy.bound i hi.le).1.trans hk.1
    have hy₂ := hk.2.trans_le (hy.bound _ hj).2
    rw [tick_succ] at hx₂ hy₂
    rw [abs_le]
    constructor <;> linarith
  apply (dist_triangle (x u) (y (tick _ i)) _).trans
  have h₁ := (dist_triangle _ _ _).trans (add_le_add (hx.near i hi u hi') (hv i hi))
  exact (add_le_add h₁ ((dist_comm _ _).trans_le (hy.near i hi _ hk))).trans he

#print axioms match_marks

end NonLocalLib.Kernel.Skorokhod
