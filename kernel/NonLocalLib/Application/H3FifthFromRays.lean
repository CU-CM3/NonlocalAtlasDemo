module

public import NonLocalLib.Application.H3FifthUnitNorm
public import NonLocalLib.Application.H3FifthOscillation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Spatial regularity from fixed rays and weak convergence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}

-- claim: H3-t4-1@1
/-- Journal pp. 625, 630–631. Fullness, (2.9) and the right limit
at zero force decay of the integer dilation operators. Combining this
with the uniform ratio argument obtains (4.1) for measurable, pointwise
regularly varying norming matrices. No spectral decay estimate or
compact-uniform matrix convergence is assumed here. -/
theorem from_rays [CompleteSpace E] [ProperSpace (E →L[ℝ] E)]
    [SecondCountableTopology (E →L[ℝ] E)] [Fintype I] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hf : Full Q (fun w => A w 1))
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t)) (hb : Matrices B)
    (hr : ∀ t : ℝ, 1 ≤ t → Tendsto (fun m => atScale B m t) atTop (𝓝 (K t)))
    (hk : ContinuousOn K (Ici 1)) (he : 0 < ε) (T : ℝ) :
    Regular (integer B) K ∧
    Tendsto (fun r => limsup (oscillation P (integer B) Y T ε r) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hp : Pointwise B K := ⟨hb,hr,hk,detected hf (actions hs hc ha hr)⟩
  exact ⟨hp.regular,short_limit hm hi hd hp.regular (integer_law hs.one_time) he T⟩

#print axioms from_rays

end Variation

end NonLocalLib.Application.H3Fifth
