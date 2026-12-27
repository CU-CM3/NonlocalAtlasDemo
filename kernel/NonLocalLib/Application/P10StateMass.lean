module

public import NonLocalLib.Application.P10StateBond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity of the long-range weighted volume on the closed body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    [m.IsNegInvariant]


namespace Bond
variable (b : Bond m) (Ω : Set X)

def weight (x : X) := ∫ t in Ω, b.g (t-x) ∂m

omit [m.IsNegInvariant] in
theorem weight_continuous : Continuous (b.weight Ω) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : Tendsto (fun y => x-y) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := x)).sub (show Tendsto (fun y : X => y) (𝓝 x) (𝓝 x) from tendsto_id)
  apply tendsto_sub_nhds_zero_iff.mp
  have h := (translate (b.finite.comp_sub_right x)).comp ht
  apply squeeze_zero_norm _ h
  intro y
  have h₁ := b.finite.comp_sub_right y
  have h₂ := b.finite.comp_sub_right x
  rw [weight,weight,← integral_sub h₁.integrableOn h₂.integrableOn]
  apply (norm_integral_le_integral_norm _).trans
  apply (setIntegral_le_integral (h₁.sub h₂).norm (Eventually.of_forall fun _ => norm_nonneg _)).trans
  dsimp only [Function.comp_apply, Pi.sub_apply]
  simp only [show ∀ t, t + (x-y) - x = t-y by intro t; abel]
  exact le_rfl

variable {Ω}

omit [m.IsNegInvariant] [FiniteDimensional ℝ X] [NormedSpace ℝ X] in
theorem positive_on_closure [NullSingletonClass m] (ho : IsOpen Ω) (hn : ∀ t, 0 ≤ b.g t)
    {r : ℝ} (hr : 0 < r) (hp : ∀ᵐ z ∂m, z ≠ 0 → ‖z‖ < r → 0 < b.g z)
    {x : X} (hx : x ∈ closure Ω) : 0 < b.weight Ω x := by
  have hi : Integrable (fun t => b.g (t-x)) (m.restrict Ω) :=
    (b.finite.comp_sub_right x).integrableOn
  apply (integral_pos_iff_support_of_nonneg (fun t => hn (t-x)) hi).mpr
  obtain ⟨t,ht,hxt⟩ := Metric.mem_closure_iff.mp hx r hr
  have ho' := isOpen_ball (x := x) (ε := r)
  have hpos : 0 < (m.restrict Ω) (ball x r) := by
    rw [Measure.restrict_apply ho'.measurableSet]
    exact (ho'.inter ho).measure_pos m ⟨t,mem_ball.mpr ((dist_comm _ _).trans_lt hxt),ht⟩
  apply hpos.trans_le
  apply measure_mono_ae
  apply ae_restrict_of_ae
  have hne : ∀ᵐ t ∂m, t ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hne,(measurePreserving_sub_right m x).quasiMeasurePreserving.ae hp]
    with t ht ht'
  intro h
  exact (ht' (sub_ne_zero.mpr ht) ((dist_eq_norm t x) ▸ mem_ball.mp h)).ne'

omit [m.IsNegInvariant] in
theorem floor_exists [NullSingletonClass m] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : ∀ t, 0 ≤ b.g t) {r : ℝ} (hr : 0 < r)
    (hp : ∀ᵐ z ∂m, z ≠ 0 → ‖z‖ < r → 0 < b.g z) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ω, a ≤ b.weight Ω x := by
  by_cases h : (closure Ω).Nonempty
  · obtain ⟨x,hx,hl⟩ := hb.isCompact_closure.exists_isMinOn h (b.weight_continuous Ω).continuousOn
    exact ⟨_,b.positive_on_closure ho hn hr hp hx,fun _ hy => hl (subset_closure hy)⟩
  exact ⟨1,one_pos,fun x hx => (h ⟨x,subset_closure hx⟩).elim⟩

end Bond

end NonLocalLib.Application.P10.Periodic.State
