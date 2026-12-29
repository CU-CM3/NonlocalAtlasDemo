module

public import NonLocalLib.Kernel.SlicePhysicalBounds
public import NonLocalLib.Application.P19SlicedMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Bounding the longitudinal initial energy using the entire zero extension -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U : Set (Body d)} {q : Body d}
variable {f J : ℝ → ℝ} {a b M K : ℝ} {δ : ℕ → ℝ}

open NonLocalLib.Kernel.Trajectory

-- claim: P19-t5-2@2
/-- Theorem 5.2. Use the longitudinal potential of the actual
zero extension and estimate the initial term by whole-line costs.
This includes jumps across the boundary. Establishing the initial
whole-line hypotheses from the original data, and reconstructing
multidimensional strains and jump sets, remain separate. -/
theorem from_initial_slices {ρ T : ℝ} {load : ℝ → SliceField U (Body d)}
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
    (hT : 0 ≤ T) (hu : ∀ n, u n 0 = u 0 0) (hv : ∀ n, v n 0 = v 0 0)
    (hinit : ∀ᵐ p ∂lineMeasure (bondMeasure d (normalization d) J) (direction q),
      FiniteSBV univ ((longitudinal hq).sectionAt (direction q) (zeroOutside (u 0 0)) p))
    (hfin : (longitudinal hq).fullCost (bondMeasure d (normalization d) J) (direction q)
      a b (zeroOutside (u 0 0)) < ∞)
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
 by
  let B := (longitudinal hq).fullCost (bondMeasure d (normalization d) J) (direction q)
    a b (zeroOutside (u 0 0))
  have h₀ (n : ℕ) : total ρ (W n) (u n) (v n) 0 ≤ B.toReal + ρ/2*‖v 0 0‖^2 := by
    rw [total,hv n]
    apply add_le_add_left
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (show B ≠ ∞ from hfin.ne),hW n 0 ⟨le_rfl,hT⟩,hu n]
    exact (longitudinal hq).physical_upper hq (normalization_nonneg d) hK hj hJ
      hc hf ha hr ht hU hb (zero_meas hU _) hinit (hd n)
  exact evolving_lines hq hK hj hJ hc hf ha hr ht hU hb hd hdl hρ hload hm h₀ hW hM hbound hx

#print axioms from_initial_slices
end NonLocalLib.Application.P19Slicing
