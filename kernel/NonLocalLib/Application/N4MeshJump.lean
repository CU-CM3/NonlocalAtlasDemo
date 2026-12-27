module

public import NonLocalLib.Application.N4MeshEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A genuine two-sided jump has infinite fractional energy in every dimension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open F1.Endpoint F1.Endpoint.Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p t a L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


/-- On a convex neighbourhood inside the domain the two value ranges are
separated by a positive gap, up to a null set, and both occur in positive
volume. This includes the local behaviour at the interior of a jump face. -/
def InteriorJump (μ : Measure E) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∃ (K : Set E) (a b : ℝ), K ⊆ Ω ∧ MeasurableSet K ∧ Convex ℝ K ∧ a < b ∧
    (∀ᵐ x ∂μ, x ∈ K → u x ≤ a ∨ b ≤ u x) ∧
    μ {x ∈ K | u x ≤ a} ≠ 0 ∧ μ {x ∈ K | b ≤ u x} ≠ 0

def signAt (a x : ℝ) := if x ≤ a then (1:ℝ) else 0

theorem sign_bound {a b x y : ℝ} (hab : a < b)
    (hx : x ≤ a ∨ b ≤ x) (hy : y ≤ a ∨ b ≤ y) :
    |signAt a x-signAt a y| ≤ ((b-a)^2)⁻¹*(x-y)^2 := by
  have ht : 0 < (b-a)^2 := pow_pos (sub_pos.mpr hab) _
  have h : 0 ≤ ((b-a)^2)⁻¹*(x-y)^2 := by positivity
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · simpa [signAt,hx,hy] using h
  · simp only [signAt,ite_eq_left hx,ite_eq_right (hab.trans_le hy).not_ge,sub_zero,abs_one]
    rw [← div_eq_inv_mul,one_le_div ht]
    nlinarith only [sub_pos.mpr hab,show b-a ≤ y-x by linarith]
  · simp only [signAt,ite_eq_right (hab.trans_le hx).not_ge,ite_eq_left hy,zero_sub,abs_neg,abs_one]
    rw [← div_eq_inv_mul,one_le_div ht]
    nlinarith only [sub_pos.mpr hab,show b-a ≤ x-y by linarith]
  simpa [signAt,(hab.trans_le hx).not_ge,(hab.trans_le hy).not_ge] using h

theorem jump_infinite (hs : 1/2 ≤ s) (hu : Measurable u)
    (hj : InteriorJump μ Ω u) :
    ∫⁻ q, ENNReal.ofReal (inc u q ^ 2) ∂pairs μ s = ⊤ := by
  obtain ⟨K,a,b,_,hm,hc,hab,he,hl,hr⟩ := hj
  apply ENNReal.not_lt_top.mp
  intro hf
  have hi : Integrable (fun q => inc u q ^ 2) (pairs μ s) := by
    exact ⟨(show Measurable _ by unfold inc;fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr hf⟩
  let v := fun x => signAt a (u x)
  have hv : Measurable v := measurable_const.ite (measurableSet_le hu measurable_const)
    measurable_const
  have h : ∀ᵐ q ∂μ.prod μ, q.1 ∈ K → q.2 ∈ K → v q.1 = v q.2 := by
    apply gap_control hm hc hs hv hi (C := ((b-a)^2)⁻¹)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with q hx hy
    exact fun h1 h2 => sign_bound hab (hx h1) (hy h2)
  rw [ae_iff] at h
  apply mul_ne_zero hl hr
  rw [← Measure.prod_prod]
  refine measure_mono_null ?_ h
  intro q hq hh
  have e := hh hq.1.1 hq.2.1
  simp [v,signAt,hq.1.2,(hab.trans_le hq.2.2).not_ge] at e

#print axioms jump_infinite

end NonLocalLib.Application.N4.Conforming
