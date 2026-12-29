module
public import NonLocalLib.Kernel.InteriorTimeTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of smooth interior tests on finite open bodies
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeProbes
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem interior_dense [CompleteSpace V] (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    Dense (innerTests U V : Set (SliceField U V)) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe]
  suffices (innerTests U V).topologicalClosure = ⊤ by rw [this]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hi : IntegrableOn (⇑v) U := (Lp.memLp v).integrable (by norm_num)
  have hz : ∀ᵐ x ∂volume, x ∈ U → v x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn ?_
    intro φ hφ hk hs
    have h₁ := hφ.of_le (by simp : (1:WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hφ.continuous
    have hp : IntegrableOn (fun x => φ x • v x) U :=
      hi.bdd_smul C hφ.continuous.aestronglyMeasurable (.of_forall hC)
    have hout : ∀ᵐ x ∂volume, x ∉ U → φ x • v x = 0 := by
      filter_upwards with x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_smul]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hout]
    apply ext_inner_left ℝ
    intro e
    obtain ⟨u,hu,he⟩ := interior_vector U e h₁ hk hs
    have ha := (Submodule.mem_orthogonal _ _).mp hv u hu
    rw [L2.inner_def] at ha
    rw [inner_zero_right,← integral_inner hp]
    refine Eq.trans (integral_congr_ae ?_) ha
    filter_upwards [he] with x hx
    rw [hx,real_inner_smul_left,real_inner_smul_right]
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mpr hz,
    Lp.coeFn_zero V 2 (volume.restrict U)] with x hx he
  exact hx.trans he.symm

#print axioms interior_dense

end NonLocalLib.Kernel.TimeProbes
