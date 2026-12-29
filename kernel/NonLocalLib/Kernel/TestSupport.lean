module
public import NonLocalLib.Kernel.ChainStrong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restriction and transport of compactly supported bond tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {μ : Measure (Body d)} [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
  {F G E : Pair d → ℝ} {A W : ℕ → Pair d → ℝ}

omit [IsFiniteMeasure (volume.restrict U)] in
theorem prod_local :
    μ.prod (volume.restrict U) = (μ.prod volume).restrict (univ ×ˢ U) := by
  simpa using (Measure.prod_restrict (μ := μ) (ν := volume) univ U)

omit [IsFiniteMeasure (volume.restrict U)] in
theorem ambient_test (hU : MeasurableSet U) (hi : Integrable F (μ.prod (volume.restrict U)))
    (hz : ∀ᵐ y ∂μ.prod volume, y.2 ∉ U → F y = 0) :
    Integrable F (μ.prod volume) ∧
    (∫ y, F y ∂μ.prod (volume.restrict U)) = (∫ y, F y ∂μ.prod volume) := by
  rw [prod_local] at hi ⊢
  have h : ∀ᵐ y ∂μ.prod volume, y ∉ univ ×ˢ U → F y = 0 := by simpa using hz
  refine ⟨?_,setIntegral_eq_integral_of_ae_compl_eq_zero h⟩
  have hj := (integrable_indicator_iff (MeasurableSet.univ.prod hU)).mpr hi
  refine hj.congr ?_
  filter_upwards [h] with y hy
  exact Set.indicator_apply_eq_self.mpr hy

omit [IsFiniteMeasure (volume.restrict U)] in
theorem transport_test (hU : MeasurableSet U) (hm : 0 < m) (hd : 0 < ε)
    (hi : Integrable (fun y => F y * G y) (μ.prod (volume.restrict U)))
    (hc : ∀ᵐ ξ ∂μ, ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ (m:ℝ)*ε →
      |G (step t (ξ,x)) - E (ξ,x)| ≤ η ∧ (x ∉ U → G (step t (ξ,x)) = 0)) :
    Integrable (chainAverage m ε (fun y => F y * G y)) (μ.prod (volume.restrict U)) ∧
      (∫ y, chainAverage m ε (fun y => F y * G y) y ∂μ.prod (volume.restrict U)) =
        ∫ y, F y * G y ∂μ.prod (volume.restrict U) := by
  have hz : ∀ᵐ y ∂μ.prod volume, y.2 ∉ U → F y * G y = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc] with y hy
    intro hx
    have hh := (hy y.2 0 le_rfl (by positivity)).2 hx
    simp [step] at hh
    rw [hh,mul_zero]
  obtain ⟨ha,he⟩ := ambient_test hU hi hz
  obtain ⟨hb,he'⟩ := chain_integral ha hm ε
  have hloc := hb.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_le_self (s := U) (μ := volume)))
  refine ⟨hloc,((ambient_test hU hloc ?_).2.trans he').trans he.symm⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc] with y hy
  intro hx
  unfold chainAverage blend
  rw [Finset.sum_eq_zero,zero_div]
  intro i hi
  have hl : (i:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi).le
  change F _ * G (step (i*ε) (y.1,y.2)) = 0
  rw [(hy y.2 (i*ε) (by positivity) (mul_le_mul_of_nonneg_right hl hd.le)).2 hx,mul_zero]

#print axioms prod_local
#print axioms ambient_test
#print axioms transport_test

end NonLocalLib.Kernel.BondPassage
