module
public import NonLocalLib.Kernel.ProbeSlope
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Longitudinal test increments and the directional mean value theorem
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {q x ξ : Body d} {U : Set (Body d)} {φ : Body d → Body d}
    {L : Body d → ℝ} {δ : ℕ → ℝ} {μ : Measure (Body d)}
    {G : Body d → Body d →L[ℝ] Body d}

def longProbe (q : Body d) (L : Body d → ℝ) (ε : ℝ) (φ : Body d → Body d) (y : Pair d) :=
  (⟪φ (y.2 + (ε * L y.1) • direction q y.1),direction q y.1⟫ -
    ⟪φ y.2,direction q y.1⟫) / (ε * L y.1)

theorem long_probe_meas (q : Body d) (hl : Measurable L) (ε : ℝ) (hφ : Continuous φ) :
    Measurable (longProbe q L ε φ) := by
  have h : Measurable (fun y : Pair d => ε * L y.1) := measurable_const.mul (hl.comp measurable_fst)
  have he : Measurable (fun y : Pair d => direction q y.1) :=
    (direction_meas q).comp measurable_fst
  have hi := hφ.measurable.comp (measurable_snd.add (h.smul he))
  exact ((continuous_inner.measurable.comp (hi.prodMk he)).sub
    (continuous_inner.measurable.comp ((hφ.measurable.comp measurable_snd).prodMk he))).div h

theorem long_probe_slope (hφ : ContDiff ℝ 1 φ) (he : 0 < ε) (hl : 0 < L ξ) (q x : Body d) :
    ∃ t ∈ Ioo (0:ℝ) (ε*L ξ), longProbe q L ε φ (ξ,x) =
      ⟪fderiv ℝ φ (x+t • direction q ξ) (direction q ξ),direction q ξ⟫ := by
  let u := direction q ξ
  let S (t : ℝ) := x + t • u
  have hs (t : ℝ) : HasDerivAt S u t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const u).const_add x)
  have h (t : ℝ) : HasDerivAt (fun r => ⟪φ (S r),u⟫) ⟪fderiv ℝ φ (S t) u,u⟫ t := by
    have h₁ := (hφ.differentiable one_ne_zero (S t)).hasFDerivAt.comp_hasDerivAt t (hs t)
    simpa only [Function.comp_apply,inner_zero_right,zero_add]
      using h₁.inner ℝ (hasDerivAt_const t u)
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope _ (fun t => ⟪fderiv ℝ φ (S t) u,u⟫)
    (mul_pos he hl) (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn
    (fun t _ => h t)
  exact ⟨t,ht,by simpa [longProbe,S,u] using hh.symm⟩

theorem long_op (A : Body d →L[ℝ] Body d) (hq : ‖q‖ = 1) (ξ : Body d) :
    |⟪A (direction q ξ),direction q ξ⟫| ≤ ‖A‖ :=
  (abs_real_inner_le_norm _ _).trans (by
    rw [dir_unit hq,mul_one]
    simpa only [dir_unit hq,mul_one] using A.le_opNorm (direction q ξ))

#print axioms long_probe_meas
#print axioms long_probe_slope
#print axioms long_op

end NonLocalLib.Kernel.BondPassage
