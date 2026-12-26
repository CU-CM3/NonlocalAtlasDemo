module

public import NonLocalLib.Application.F5SlabSublevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, sharp localized perimeter bound
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem gradient_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun z => ‖fderiv ℝ f z‖) :=
  ((hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (μ := vol)
    (hc.fderiv ℝ)).norm

theorem applied_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hv : Continuous V) : Integrable (fun z => fderiv ℝ f z (V z)) := by
  apply ((hf.continuous_fderiv one_ne_zero).clm_apply hv).integrable_of_hasCompactSupport
  exact (hc.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono (by
    intro z hz he
    change fderiv ℝ f z = 0 at he
    exact hz (by simp [he])))

theorem Approx.weighted_bound (m : Approx b Ω E) (he : MeasurableSet E)
    (hf : ContDiff ℝ 1 f) (hh : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    m.area f ≤ ∫ z in E, ‖fderiv ℝ f z‖ := by
  refine le_of_tendsto (m.area_limit (weight_compact hf hc)) ?_
  filter_upwards with i
  let W := m.seq i
  have hw : Field Ω W := m.fields i
  have hi := gradient_int hf hc
  have hj := applied_int hf hc hw.smooth.continuous
  have hk := (int_div b hw.smooth hw.compact).integrableOn.bdd_mul
    hf.continuous.measurable.aestronglyMeasurable
    (c := 1) (ae_of_all ((vol).restrict E) fun z => by
      rw [Real.norm_of_nonneg (hh z).1]; exact (hh z).2)
  have hp : Integrable (price f W) := hi.sub hj
  have ht := m.compare_sublevels he hw hf hh hc hs hp
  have hd : div b (f • W) = fun z => f z * div b W z + fderiv ℝ f z (W z) :=
    funext fun z => div_smul b (hf.differentiable one_ne_zero _) (hw.smooth.differentiable one_ne_zero _)
  change (∫ z in E, div b (f • W) z) ≤ _
  rw [hd,integral_add hk hj.integrableOn]
  unfold price at ht
  rw [integral_sub hi.integrableOn hj.integrableOn] at ht
  exact le_sub_iff_add_le.mp ht

#print axioms Approx.weighted_bound

end NonLocalLib.Application.F5.ClassicalArea
