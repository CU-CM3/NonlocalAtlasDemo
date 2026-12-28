module

public import NonLocalLib.Kernel.SliceMotion
public import NonLocalLib.Application.P19Slicing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Uniform integrated fracture bounds along the vector motion -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U : Set (Body d)} {q : Body d}
variable {f J : ℝ → ℝ} {a b M K : ℝ} {δ : ℕ → ℝ}

open NonLocalLib.Kernel.Trajectory

-- claim: P19-t5-2@1
/-- The time-uniform bound on the limiting slice energies. The equation
and initial energy bound control the actual zero-extended potentials.
The argument uses the L² limit at each time and allows the exceptional
lines to depend on time. No multidimensional structure theorem is
assumed or concluded here. -/
theorem evolving_lines {ρ T B : ℝ} {load : ℝ → SliceField U (Body d)}
    {W : ℕ → SliceField U (Body d) → ℝ} {u v A g : ℕ → ℝ → SliceField U (Body d)}
    {x : ℝ → SliceField U (Body d)}
    (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hm : ∀ n, Motion ρ T load (W n) (u n) (v n) (A n) (g n))
    (h0 : ∀ n, total ρ (W n) (u n) (v n) 0 ≤ B)
    (hW : ∀ n, ∀ t ∈ Icc 0 T, ENNReal.ofReal (W n (u n t)) =
      (longitudinal hq).potential U (normalization d) J f (δ n) (zeroOutside (u n t)))
    (hM : 0 ≤ M) (hbound : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M)
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => u n t) atTop (𝓝 (x t))) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T,
    let e := direction q
    let ν := lineMeasure (bondMeasure d (normalization d) J) e
    (∀ᵐ p ∂ν, FiniteSBV (windowSet U e p) ((longitudinal hq).sectionAt e (x t) p) ∧
      MemLp ((longitudinal hq).sectionAt e (x t) p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound ν (fun p => griffith (windowSet U e p) a b ((longitudinal hq).sectionAt e (x t) p))
      (ENNReal.ofReal R) :=
  (longitudinal hq).dynamic hq (normalization_nonneg d) hK hj hJ hc hf ha hr ht hU hb hd hdl hρ hload
    hm h0 hW hM hbound hx

#print axioms evolving_lines
end NonLocalLib.Application.P19Slicing
