module

public import NonLocalLib.Application.G8MinimumScaleBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous removal of all labels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

namespace Profile
variable [Fintype ι] (B : Profile E)

def mask (r : ℝ) (p : ι → E) (x : E) := 1 - ∑ i, B.bump r (p i) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem regular (r : ℝ) (p : ι → E) : ContDiff ℝ ∞ (B.mask r p) := by
  unfold mask
  exact contDiff_const.sub (ContDiff.sum fun i _ => B.rescale r (p i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem clear (hr : 0 < r) {x : E} (hx : ∀ i, r ≤ dist x (p i)) :
    ∀ᶠ y in 𝓝 x, B.mask r p y = 1 := by
  filter_upwards [eventually_all.mpr (fun i => B.outside hr (hx i))] with y hy
  simp [mask,hy]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem isolated (h : LabelData μ Ω γ p a b s) (hr : 0 < r) (hr' : 2*r ≤ s)
    (i : ι) {x : E} (hx : dist x (p i) < r) :
    B.mask r p =ᶠ[𝓝 x] fun y => 1 - B.bump r (p i) y := by
  classical
  have H : ∀ j, ∀ᶠ y in 𝓝 x, j ≠ i → B.bump r (p j) y = 0 := by
    intro j
    by_cases hj : j = i
    · simp [hj]
    have hd : r ≤ dist x (p j) := by
      linarith [h.separate i j (Ne.symm hj),dist_triangle (p j) x (p i),dist_comm (p j) x]
    exact (B.outside hr hd).mono fun _ hy _ => hy
  filter_upwards [eventually_all.mpr H] with y hy
  unfold mask
  rw [Finset.sum_eq_single i (fun j _ hj => hy j hj) (by simp)]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem zero_near (h : LabelData μ Ω γ p a b s) (hr : 0 < r) (hr' : 2*r ≤ s)
    (i : ι) {x : E} (hx : dist x (p i) < r/2) :
    ∀ᶠ y in 𝓝 x, B.mask r p y = 0 := by
  filter_upwards [B.isolated h hr hr' i (hx.trans (half_lt_self hr)),B.inside hr hx] with y h₁ h₂
  rw [h₁,h₂,sub_self]

end Profile

end NonLocalLib.Application.G8.Balls.Variational
