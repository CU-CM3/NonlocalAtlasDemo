module

public import NonLocalLib.Kernel.SliceAmbient
public import NonLocalLib.Kernel.SliceReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Lipton 2016, Theorem 6.4, (6.115)–(6.120) -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U : Set (Body d)} {q : Body d}
variable {f J : ℝ → ℝ} {a b M K : ℝ} {δ : ℕ → ℝ}
variable {w : Body d → Body d} {z : ℕ → Body d → Body d}

def normalization (d : ℕ) : ℝ := (volume.real (Metric.ball (0:Body d) 1))⁻¹

theorem normalization_nonneg (d : ℕ) : 0 ≤ normalization d :=
  inv_nonneg.mpr measureReal_nonneg

-- claim: P19-t6-4@2
/-- Longitudinal strain energy. With C equal to the reciprocal of unit
ball volume, the effective weight is J / (ε ω). The displacement
sequence is only assumed to converge in the ambient L² space.
The conclusion gives a measurable integrable upper bound on both
line costs. The passage to SBD and the geometric formula for the
multidimensional jump measure are separate. -/
theorem integrated_lines (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hL : liminf (fun n => (longitudinal hq).potential U (normalization d) J f (δ n) (z n)) atTop < ∞) :
    let e := direction q
    let ν := lineMeasure (bondMeasure d (normalization d) J) e
    (∀ᵐ p ∂ν, FiniteSBV (windowSet U e p) ((longitudinal hq).sectionAt e w p) ∧
      MemLp ((longitudinal hq).sectionAt e w p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound ν (fun p => griffith (windowSet U e p) a b ((longitudinal hq).sectionAt e w p))
      (liminf (fun n => (longitudinal hq).potential U (normalization d) J f (δ n) (z n)) atTop) :=
  (longitudinal hq).ambient hq (normalization_nonneg d) hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv
    hM hzM hL

#print axioms normalization_nonneg
#print axioms integrated_lines
end NonLocalLib.Application.P19Slicing
