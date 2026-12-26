module

public import NonLocalLib.Application.F5SlabPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a localized flux comparison across the transition region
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

def mixed (b : OrthonormalBasis (Fin n) ℝ X) (V W : X → X) (g : X → ℝ) (z : X) :=
  g z * div b W z + (1-g z) * div b V z

theorem mixed_abs (b : OrthonormalBasis (Fin n) ℝ X) (hg : g z ∈ Icc (0:ℝ) 1) :
    ‖mixed b V W g z‖ ≤ ‖div b W z‖ + ‖div b V z‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hg.1,Real.norm_of_nonneg (sub_nonneg.mpr hg.2)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hg.2)
    (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hg.1))

theorem mixed_int (b : OrthonormalBasis (Fin n) ℝ X) (hw : Field Ω W) (hv : Field Ω V)
    (hf : Continuous g) (hg : ∀ z, g z ∈ Icc (0:ℝ) 1) :
    Integrable (mixed b V W g) := by
  have hi := int_div b hw.smooth hw.compact
  have hj := int_div b hv.smooth hv.compact
  exact (hi.bdd_mul hf.measurable.aestronglyMeasurable (c:=1) (ae_of_all _ fun z =>
    (Real.norm_of_nonneg (hg z).1).trans_le (hg z).2)).add
    (hj.bdd_mul (continuous_const.sub hf).measurable.aestronglyMeasurable
      (c:=1) (ae_of_all _ fun z =>
        (Real.norm_of_nonneg (sub_nonneg.mpr (hg z).2)).trans_le (sub_le_self _ (hg z).1)))

theorem Approx.blend (m : Approx b Ω E) (hw : Field Ω W) (hv : Field Ω V)
    (hf : ContDiff ℝ 1 f) (hi : Integrable (price f W))
    (ha : 0 < a) (hd : 0 < d) (t : ℝ) :
    (∫ z in E, mixed b V W (slice f a t d) z) ≤ m.total +
      (belowMass f (price f W) E (t+(1+2*a)*d) - belowMass f (price f W) E t)/d := by
  let g := slice f a t d
  let u : X → ℝ := (fun _ => (1:ℝ)) - g
  let F (s : ℝ) := {y | f y ≤ s}.indicator (price f W)
  let s := t+(1+2*a)*d
  have hF (r : ℝ) : IntegrableOn (F r) E := (hi.indicator
    (isClosed_le hf.continuous continuous_const).measurableSet).integrableOn
  have hg : ContDiff ℝ 1 g := slice_smooth hf _ _ _
  have hh (z : X) : g z ∈ Icc (0:ℝ) 1 := slow_bounds ha _
  have hgw : WeightFn g := ⟨hg,1,one_pos,fun z => by rw [abs_of_nonneg (hh z).1];exact (hh z).2⟩
  have hw' := hw.regular.smul hg
  have hv' : Regular Ω (u • V) := hv.regular.smul (contDiff_const.sub hg)
  have hleft := (mixed_int b hw hv hg.continuous hh).integrableOn (s:=E)
  have hpair := (int_div b hw'.smooth hw'.compact).integrableOn.add
    ((int_div b hv'.smooth hv'.compact).integrableOn (s:=E))
  have hright := ((hF s).sub (hF t)).div_const d
  have hcmp := integral_mono hleft (hpair.add hright) (fun z => by
    change mixed b V W g z ≤ div b (g • W) z + div b (u • V) z + (F s z - F t z)/d
    unfold u
    rw [pair_point b hw hv hg,mixed]
    unfold g F s
    rw [slice_deriv hf,slice_deriv hf]
    linarith only [pitch_cost hw hv ha hd t z f])
  rw [integral_add' hpair hright] at hcmp
  refine hcmp.trans (add_le_add (weighted_pair m hw hv hgw hh) ?_)
  rw [integral_div,integral_sub' (hF s) (hF t)]
  exact le_rfl

#print axioms Approx.blend

end NonLocalLib.Application.F5.ClassicalArea
