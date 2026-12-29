module
public import NonLocalLib.Kernel.TangentLimit
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional increments of a scalar smooth test at arbitrary positive lengths
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {φ : Body d → ℝ} {L : Body d → ℝ}

def probe (q : Body d) (L : Body d → ℝ) (ε : ℝ) (φ : Body d → ℝ) (y : Pair d) :=
  (φ (y.2 + (ε * L y.1) • direction q y.1) - φ y.2) / (ε * L y.1)

theorem probe_meas (q : Body d) (hl : Measurable L) (ε : ℝ) (hφ : Continuous φ) :
    Measurable (probe q L ε φ) := by
  have h : Measurable (fun y : Pair d => ε * L y.1) := measurable_const.mul (hl.comp measurable_fst)
  exact ((hφ.measurable.comp (measurable_snd.add (h.smul ((direction_meas q).comp
    measurable_fst)))).sub (hφ.measurable.comp measurable_snd)).div h

theorem probe_slope (hφ : ContDiff ℝ 1 φ) (he : 0 < ε) (hl : 0 < L ξ) (q x : Body d) :
    ∃ t ∈ Ioo (0:ℝ) (ε*L ξ), probe q L ε φ (ξ,x) =
      ⟪gradient φ (x+t • direction q ξ),direction q ξ⟫ := by
  let u := direction q ξ
  let S (t : ℝ) := x + t • u
  have hs (t : ℝ) : HasDerivAt S u t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const u).const_add x)
  have h (t : ℝ) : HasDerivAt (φ ∘ S) ⟪gradient φ (S t),u⟫ t :=
    ((hφ.differentiable one_ne_zero (S t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hs t))
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope _ (fun t => ⟪gradient φ (S t),u⟫)
    (mul_pos he hl) (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn
    (fun t _ => h t)
  exact ⟨t,ht,by simpa [probe,S,u] using hh.symm⟩

#print axioms probe_meas
#print axioms probe_slope

end NonLocalLib.Kernel.BondPassage
