module

public import NonLocalLib.Application.N11ShiftProfile
public import NonLocalLib.Kernel.BondScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Fractional diagonal control by squared translation bounds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Set Filter
open NonLocalLib.Kernel.Fractional
open NonLocalLib.Kernel.BondScale hiding energy

variable {d q : ℕ} {u : Space d → ℝ} {t h C : ℝ}

theorem transported (z x : Space d) :
    loss t u (x,x+z) = weight t z * (increment univ u z x)^2 := by
  simp only [loss,increment,mem_univ,and_self,↓reduceIte,dist_self_add_right,weight,
    finrank_euclideanSpace_fin]
  rw [show -(d:ℝ)-t = -((d:ℝ)+t) by ring,rpow_neg (norm_nonneg z),sub_sq_comm,
    div_eq_mul_inv,mul_comm]

theorem energy_of_translation (hu : Square u)
    (hi : Integrable (fun z => weight t z * shift univ u z)) :
    Integrable (loss t u) (volume.prod volume) ∧
    energy t u = ∫ z, weight t z * shift univ u z := by
  let T : Space d × Space d → Space d × Space d := fun p => (p.2,p.2+p.1)
  let ν := (volume : Measure (Space d)).prod (volume : Measure (Space d))
  have ht : MeasurePreserving T ν ν := measurePreserving_prod_add_swap volume volume
  have hm : Measurable (loss t u) := by
    have := hu.measurable
    unfold loss
    fun_prop
  have he (z : Space d) : (∫ x, (loss t u ∘ T) (z,x)) =
      weight t z * shift univ u z := by
    change (∫ x, loss t u (x,x+z)) = _
    simp_rw [transported]
    rw [integral_const_mul,shift]
  have hj : Integrable (loss t u ∘ T) ν := by
    refine (integrable_prod_iff (hm.comp ht.measurable).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with z
      change Integrable (fun x => loss t u (x,x+z)) volume
      simp_rw [transported]
      exact (hu.integrable MeasurableSet.univ _).const_mul _
    have hn (p) : ‖(loss t u ∘ T) p‖ = (loss t u ∘ T) p :=
      Real.norm_of_nonneg (loss_pos ..)
    simp_rw [hn,he]
    exact hi
  refine ⟨(ht.integrable_comp hm.aestronglyMeasurable).mp hj,?_⟩
  calc
    _ = ∫ p, (loss t u ∘ T) p ∂ν := by
      have eq := integral_map ht.measurable.aemeasurable
        (hm.aestronglyMeasurable (μ:=ν.map T))
      rw [ht.map_eq] at eq
      exact eq
    _ = _ := by
      rw [integral_prod _ hj]
      simp_rw [he]

-- claim: N11-t5@1
/-- For a zero-extended nodal function, a near-field translation
bound and a mass estimate imply finite energy and the diagonal scale
h^(d-2s), with t=2s. The alternatives are q=1 for t below one and
q=2 for t below two. -/
theorem shift_energy [NeZero d] (ht : admissible q t) (hh : 0 < h)
    (hu : Square u) (mass_bound : 4 * mass u ≤ C * h^d)
    (near : ∀ z, ‖z‖ ≤ h → shift univ u z ≤ C*h^d*(‖z‖/h)^q) :
    Integrable (loss t u) (volume.prod volume) ∧
    energy t u ≤ (C * costShift d q t) * h^((d:ℝ)-t) := by
  have bound (z : Space d) : weight t z * shift univ u z ≤ radialCost d q t h C z := by
    rw [radialCost,← rescale_template d q t hh,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg ..)
    unfold profile
    split_ifs with h1
    · exact (near z ((div_le_one hh).mp h1)).trans_eq (by ring)
    exact (shift_bound hu MeasurableSet.univ z).trans
      (mass_bound.trans_eq (by ring))
  have hi : Integrable (radialCost d q t h C) volume :=
    (((template_integrable ht).comp_smul
      (inv_ne_zero hh.ne')).const_mul (h^(-t))).mul_const C
  have hj := hi.mono_nonneg
    ((weight_measurable t).mul (hu.meas_shift MeasurableSet.univ)).aestronglyMeasurable
    (Eventually.of_forall fun z => mul_nonneg (weight_nonneg ..) (shift_nonneg ..))
    (Eventually.of_forall bound)
  obtain ⟨h1,h2⟩ := energy_of_translation hu hj
  exact ⟨h1,h2.trans_le ((integral_mono hj hi bound).trans_eq (scale_total d q t C hh))⟩

#print axioms energy_of_translation
#print axioms shift_energy

end NonLocalLib.Application.N11.Critical
