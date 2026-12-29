module
public import NonLocalLib.Kernel.BondDetection
public import NonLocalLib.Kernel.ChartSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering a surface by integration against the radial bond measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

theorem Covered.bond_area (h : Covered k J) (hd : d = k+1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hj : Measurable W) (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K) :
    (∫⁻ ξ, total (direction q ξ) J ∂bondMeasure d C W) =
      ENNReal.ofReal (C * (radialMass d W * (2 * omega k))) * surface k (Body d) J := by
  have he : finrank ℝ (Body d) = k+1 := (finrank_euclideanSpace_fin ..).trans hd
  obtain ⟨N,hN⟩ := h.orient
  let := h.sfinite he
  let := weight_finite d hC ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)) hW
  have hm : Measurable (fun p : Body d × Body d =>
      ENNReal.ofReal |⟪N p.2,direction q p.1⟫|) := by
    have hi : Continuous (fun p : Body d × Body d => |⟪p.1,p.2⟫|) := by fun_prop
    exact (hi.measurable.comp
      ((hN.normal.comp measurable_snd).prodMk ((direction_meas q).comp measurable_fst))).ennreal_ofReal
  simp_rw [fun ξ => hN.coarea he (dir_unit hq ξ),weighted]
  rw [lintegral_lintegral_swap hm.aemeasurable,← setLIntegral_const]
  exact lintegral_congr_ae (hN.unit_ae.mono fun x hx => bond_cosine hd hk hx q hC hj hp hW)

#print axioms Covered.bond_area

end NonLocalLib.Kernel.Slicing
