module

public import NonLocalLib.Kernel.CrackGauge
public import NonLocalLib.Kernel.SliceReadings
public import NonLocalLib.Kernel.CrackExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The antiplane physical potential controls the mean internal variation -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


variable {L : ℝ}

theorem point_cost (H : Potential f a b) (hg : gauge f M L)
    (hc : 0 < c) (he : 0 < ε) {ξ : Body d} (hξ : ξ ∈ active d J c)
    {z : ℝ} (hz : |z| ≤ 2*M) :
    ENNReal.ofReal |z| ≤ ENNReal.ofReal ε + ENNReal.ofReal (L*ε/c) *
      ENNReal.ofReal (1*J ‖ξ‖/ε*f (z^2/(ε*‖ξ‖))) := by
  have hn := hξ.1.1
  have ht := H.nonneg (show 0 ≤ z^2/(ε*‖ξ‖) by positivity)
  have hl := hg.1
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add he.le
    (mul_nonneg (by positivity) (mul_nonneg
      (div_nonneg (mul_nonneg zero_le_one (hc.le.trans hξ.2)) he.le) ht))]
  apply ENNReal.ofReal_le_ofReal
  refine (hg.2 _ _ _ hz he ⟨hn,hξ.1.2.le⟩).trans ?_
  apply add_le_add_right
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht
  field_simp
  exact hξ.2

theorem mean_cost (hw : Field U w M) (H : Potential f a b) (hg : gauge f M L)
    (hc : 0 < c) (he : 0 < ε) (hA : MeasurableSet A) (hs : A ⊆ active d J c) :
    ENNReal.ofReal (∫ ξ in A, internal U w (ε • ξ)) ≤
      (ENNReal.ofReal ε * volume A)*volume U +
      ENNReal.ofReal (L*ε/c) * (transverse d).potential U 1 J f ε w := by
  have hf : volume A ≠ ∞ := (measure_mono (hs.trans active_near)).trans_lt measure_ball_lt_top |>.ne
  have hg' : Measurable (fun ξ : Body d => ε • ξ) := by fun_prop
  have hm : Measurable (Function.uncurry (fun ξ x => ENNReal.ofReal (changeAt w (ε • ξ) x))) :=
    (hw.meas_change.comp ((hg'.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  rw [ofReal_integral_eq_lintegral_ofReal (hw.internal_int hf hg')
    (.of_forall fun _ => internal_nonneg _ _ _)]
  have hi (ξ : Body d) : ENNReal.ofReal (internal U w (ε • ξ)) =
      ∫⁻ x in U, ENNReal.ofReal (changeAt w (ε • ξ) x) :=
    ofReal_integral_eq_lintegral_ofReal (hw.integrable_change _).integrableOn
      (.of_forall (change_nonneg _ _))
  simp_rw [hi]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hb : ∀ᵐ ξ ∂volume.restrict A, ∀ᵐ x ∂volume.restrict U, changeAt w (ε • ξ) x ≤ 2*M :=
    .of_forall fun ξ => ae_restrict_of_ae (hw.change_bound _)
  have hb' : ∀ᵐ x ∂volume.restrict U, ∀ᵐ ξ ∂volume.restrict A, changeAt w (ε • ξ) x ≤ 2*M := by
    have hq : Measurable (fun p : Body d × Body d => changeAt w (ε • p.1) p.2) :=
      hw.meas_change.comp ((hg'.comp measurable_fst).prodMk measurable_snd)
    exact (Measure.ae_ae_comm (p := fun ξ x => changeAt w (ε • ξ) x ≤ 2*M)
      (measurableSet_le hq measurable_const)).mp hb
  have heq : (∫⁻ x in U, ∫⁻ _ξ in A, ENNReal.ofReal ε) =
      ENNReal.ofReal ε * volume A * volume U := by simp
  rw [← heq,Projection.potential,← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne,
    ← lintegral_add_left measurable_const]
  apply lintegral_mono_ae
  filter_upwards [hb'] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  refine le_trans ?_ (add_le_add le_rfl (lintegral_mono_set (hs.trans active_near)))
  rw [← lintegral_add_left measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hA,hx] with ξ hξ ht
  exact point_cost H hg hc he (hs hξ) ht

#print axioms point_cost
#print axioms mean_cost
end NonLocalLib.Kernel.FractureScale
