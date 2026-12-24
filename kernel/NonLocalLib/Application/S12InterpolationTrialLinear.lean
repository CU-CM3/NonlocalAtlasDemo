module

public import NonLocalLib.Application.S12InterpolationTrialGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Subtracting the actual collocation equations

Both the displacement and the dilatation are projected.
Separate row integrability guarantees linearity even with
singular kernels. The exterior data need only match at
grid sites for the coefficient difference to be a trial
field with homogeneous exterior data.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

omit [DecidableEq ι] [Fintype ι] in
theorem grad_subtract (i : ι) (x : ι → ℝ)
    (a : Integrable (gradRow i u x) ν) (b : Integrable (gradRow i v x) ν) :
    gradOp ν i (u-v) x = gradOp ν i u x - gradOp ν i v x := by
  unfold gradOp
  rw [← integral_sub a b]
  apply integral_congr_ae
  filter_upwards with s
  simp only [gradRow,inc,Pi.sub_apply]
  ring

omit [DecidableEq ι] in
theorem pair_subtract (i j : ι) (x : ι → ℝ)
    (a : Integrable (pairRow i j u x) ν) (b : Integrable (pairRow i j v x) ν) :
    pairOp ν i j (u-v) x = pairOp ν i j u x - pairOp ν i j v x := by
  unfold pairOp
  rw [← integral_sub a b]
  apply integral_congr_ae
  filter_upwards with s
  simp only [pairRow,Pi.sub_apply]
  ring

theorem divergence_subtract (m : Mesh h Hmax) (a : Rows ν h U) (b : Rows ν h V) :
    divergence ν (project h (U-V)) =
      divergence ν (project h U) - divergence ν (project h V) := by
  funext x
  rw [Pi.sub_apply,divergence,divergence,divergence,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [project,Pi.sub_apply,RK_sub m]
  exact grad_subtract _ _ (a.inner j x) (b.inner j x)

theorem bonds_subtract (m : Mesh h Hmax) (a : Rows ν h U) (b : Rows ν h V)
    (i : ι) (x : ι → ℝ) : bonds ν (project h (U-V)) i x =
      bonds ν (project h U) i x - bonds ν (project h V) i x := by
  rw [bonds,bonds,bonds,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [project,Pi.sub_apply,RK_sub m]
  exact pair_subtract _ _ _ (a.pair i j x) (b.pair i j x)

theorem projected_subtract (m : Mesh h Hmax) (a : Rows ν h U) (b : Rows ν h V)
    (α β : ℝ) : projectedOp ν h α β (U-V) =
      projectedOp ν h α β U - projectedOp ν h α β V := by
  funext i x
  simp only [Pi.sub_apply,projectedOp]
  rw [bonds_subtract m a b,divergence_subtract m a b,RK_sub m,
    grad_subtract _ _ (a.outer i x) (b.outer i x)]
  ring

theorem homogeneous_error (m : Mesh h Hmax) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B)
    (z : InteriorArray h Ω (U-V)) (α β : ℝ) :
    projectedOp ν h α β (U-V) = projectedOp ν h α β U - projectedOp ν h α β V := by
  have e := projected_subtract m (smooth_rows m q a d hb)
    (array_rows m q.toMoment bounded z) α β
  rw [sub_sub_cancel] at e
  rw [e,sub_sub_cancel]

#print axioms homogeneous_error

end NonLocalLib.Application.S12.Interpolation
