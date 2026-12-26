module

public import NonLocalLib.Application.H9ContinueWeakTriangle
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The integral formulation of the time derivatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

/-- Continuous representatives of the time derivatives through k−1.
The weak derivative is specified by its primitive at every lower
order, a one-dimensional Bochner FTC formulation. The weighted
integrability required in the theorem yields L¹ on the observation
interval. No derivative is evaluated at a singular time. -/
structure WeakTimeDerivatives (Y : ℕ → ℝ → E) (k : ℕ) (T : ℝ) : Prop where
  cont : ∀ j < k, ContinuousOn (Y j) (Icc 0 T)
  measurable : AEStronglyMeasurable (Y k) (volume.restrict (Ioo 0 T))
  primitive : ∀ j < k, ∀ t ∈ Icc 0 T, Y j t = Y j 0 + ∫ r in Ioo 0 t, Y (j+1) r

variable {Y : ℕ → ℝ → E}

theorem WeakTimeDerivatives.restrict (h : WeakTimeDerivatives Y k T) (ht : t ≤ T) :
    WeakTimeDerivatives Y k t :=
  ⟨fun j hj => (h.cont j hj).mono (Icc_subset_Icc le_rfl ht),
    h.measurable.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht) le_rfl),
    fun j hj s hs => h.primitive j hj s (Icc_subset_Icc le_rfl ht hs)⟩

theorem WeakTimeDerivatives.last (h : WeakTimeDerivatives Y k T)
    (ht : 0 < T) (hq : q ≤ 0) (hw : IntegrableOn (weighted T q (Y k)) (Ioo 0 T)) :
    IntegrableOn (Y k) (Ioo 0 T) :=
  regular_weight ht hq h.measurable hw

theorem WeakTimeDerivatives.prolong (h : WeakTimeDerivatives Y (k-1) T) (hk : 2 ≤ k)
    (ht : 0 < T) : WeakTimeDerivatives (H9Continue.prolong Y) k T := by
  have hc := h.cont 0 (by omega)
  constructor
  · intro j hj
    cases j with
    | zero =>
      have he := intervalIntegral.continuousOn_primitive_interval
        (f := Y 0) (μ := volume) (a := 0) (b := T)
        (by rw [uIcc_of_le ht.le]; exact hc.integrableOn_Icc)
      rw [uIcc_of_le ht.le] at he
      exact he
    | succ j => exact h.cont j (by omega)
  · rw [prolong_last (by omega)]
    exact h.measurable
  intro j hj t hs
  cases j with
  | zero =>
    rw [prolong_zero,zero_add]
    exact (intervalIntegral.integral_of_le hs.1).trans integral_Ioc_eq_integral_Ioo
  | succ j => exact h.primitive j (by omega) _ hs

theorem WeakTimeDerivatives.integrable (h : WeakTimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (ht : t ≤ T) (hj : j ≤ k) :
    IntegrableOn (Y j) (Ioo 0 t) := by
  apply IntegrableOn.mono_set _ (Ioo_subset_Ioo le_rfl ht)
  rcases hj.eq_or_lt with rfl|hj
  · exact hD
  · exact (h.cont _ hj).integrableOn_Icc.mono_set Ioo_subset_Icc_self

variable [CompleteSpace E]

theorem WeakTimeDerivatives.parts (h : WeakTimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (ht : t ∈ Icc 0 T) (hj : j+1 < k) :
    taylorTail (Y (j+1)) (j+1) t =
      divided (j+1) t • Y (j+1) 0 + taylorTail (Y (j+2)) (j+2) t := by
  let f := fun s => divided j (t-s)
  have hf : IntegrableOn f (Ioo 0 t) :=
    (((divided_cont j).comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  let p := fun s => ∫ r in Ioo 0 s, Y (j+2) r
  have hp : IntegrableOn (fun s => f s • p s) (Ioo 0 t) := by
    have hc : ContinuousOn p (Icc 0 t) := by
      apply (((h.cont _ hj).mono (Icc_subset_Icc le_rfl ht.2)).sub
        (continuousOn_const (c := Y (j+1) 0))).congr
      intro s hs
      dsimp only [Pi.sub_apply]
      rw [h.primitive _ hj _ (Icc_subset_Icc le_rfl ht.2 hs),add_sub_cancel_left]
    exact weight_prod ((divided_cont j).comp (continuous_const.sub continuous_id))
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [taylor_integral,taylor_integral]
  have he : (∫ s in Ioo 0 t, divided j (t-s) • Y (j+1) s) =
      ∫ s in Ioo 0 t, f s • Y (j+1) 0 + f s • p s := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [h.primitive _ hj _ (Icc_subset_Icc le_rfl ht.2 (Ioo_subset_Icc_self hs)),smul_add]
  rw [he,integral_add (Integrable.smul_const hf _) hp,integral_smul_const,
    show (∫ s in Ioo 0 t, f s) = _ from divided_integral j ht.1,sub_zero,
    show (∫ s in Ioo 0 t, f s • p s) = _ from triangular_exchange hf
      (h.integrable hD ht.2 hj)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [show (∫ s in Ioo r t, f s) = _ from divided_integral j hr.2.le]

#print axioms WeakTimeDerivatives.parts

end NonLocalLib.Application.H9Continue
