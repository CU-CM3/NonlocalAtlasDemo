module

public import NonLocalLib.Application.P18P19Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P18P19.BondFlow
open scoped NNReal RealInnerProductSpace

/-!
# P18 and P19 · A uniform initial-energy bound including the exterior

The datum is zero-extended before testing a segment. Mesh-independent
initial energy follows from an L¹ control of squared elastic strain away
from the crack and a swept-volume bound for segments that meet it. The
assumptions concern only the geometry and initial field. No comparison
of a nonlocal energy with an interior-only fracture energy is assumed.
-/

namespace NonLocalLib.Application.P18P19.BondFlow

open Interaction

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : Set X}


local notation "H" => Lp V 2 (volume.restrict D)

/-- On segments not charged to the crack, use the mean squared strain
estimate. The swept set must also include any jumps at the exterior.
The bound on the exceptional volume is required for a.e. offset. -/
structure SegmentBound (u : H) (e : X → V) where
  strainSq : X → ℝ
  meas : Measurable strainSq
  nonneg : ∀ x, 0 ≤ strainSq x
  finite : Integrable strainSq
  area : ℝ
  pos : 0 ≤ area
  hit : X → Set X
  bound : ∀ᵐ z ∂volume, MeasurableSet (hit z) ∧ volume (hit z) ≠ ⊤ ∧
    volume.real (hit z) ≤ area * ‖z‖ ∧
    ∀ᵐ x ∂volume, x ∉ hit z →
      (⟪e z, field u (x + z) - field u x⟫ / Real.sqrt ‖z‖) ^ 2 ≤
        ‖z‖ * ∫ t in Icc (0 : ℝ) 1, strainSq (x + t • z)

/-- Upper tangent and saturation bounds for the cohesive profile. -/
structure Envelope (p : Profile) where
  A : ℝ
  B : ℝ
  a : 0 ≤ A
  b : 0 ≤ B
  tangent : ∀ r, p.value r ≤ A * r ^ 2
  cap : ∀ r, p.value r ≤ B

namespace SegmentBound

variable {u : Lp V 2 (volume.restrict D)} {e : X → V} (s : SegmentBound u e) {p : Profile} (w : Envelope p)

def budget := w.A * (∫ x, s.strainSq x) + w.B * s.area


theorem positive : 0 ≤ s.budget w := by
  exact add_nonneg (mul_nonneg w.a (integral_nonneg s.nonneg)) (mul_nonneg w.b s.pos)

/-- The full-space integral of the mean elastic strain is independent
of the displacement of the endpoints, by translation invariance. -/
theorem average (z : X) :
    Integrable (fun x => ∫ t in Icc (0 : ℝ) 1, s.strainSq (x + t • z)) ∧
    (∫ x, ∫ t in Icc (0 : ℝ) 1, s.strainSq (x + t • z)) = ∫ x, s.strainSq x := by
  let f (x : X) (t : ℝ) := s.strainSq (x + t • z)
  have hi : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    apply (integrable_prod_iff' (s.meas.comp
      (measurable_fst.add (measurable_snd.smul_const z))).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun t => s.finite.comp_add_right (t • z), ?_⟩
    have eq (t : ℝ) : (∫ x, ‖s.strainSq (x + t • z)‖) = ∫ x, ‖s.strainSq x‖ :=
      integral_add_right_eq_self (fun x => ‖s.strainSq x‖) (t • z)
    change Integrable (fun t : ℝ => ∫ x, ‖s.strainSq (x + t • z)‖) _
    simp_rw [eq]
    exact integrableOn_const measure_Icc_lt_top.ne
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ x, ∫ t in Icc (0 : ℝ) 1, f x t) = _
  rw [integral_integral_swap hi]
  have h (t : ℝ) : (∫ x, f x t) = ∫ x, s.strainSq x :=
    integral_add_right_eq_self s.strainSq (t • z)
  simp_rw [h]
  simp [Real.volume_real_Icc]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Estimate each fixed-offset row before averaging over the influence
kernel. The two terms control intact and broken segments respectively. -/
theorem row (hD : MeasurableSet D) (S : Set X) (k : Interaction X V) (he : k.e = e) :
    ∀ᵐ z ∂volume, (∫ x in S, p.value (k.strain u (z,x))) ≤ s.budget w * ‖z‖ := by
  filter_upwards [s.bound] with z hz
  obtain ⟨m, f, a, g⟩ := hz
  let y (x : X) := ∫ t in Icc (0 : ℝ) 1, s.strainSq (x + t • z)
  let q : X → ℝ := (s.hit z).indicator (fun _ => w.B)
  let t (x : X) := (w.A * ‖z‖) * y x + q x
  have iy : Integrable y := (s.average z).1
  have iq : Integrable q := (integrable_indicator_iff m).mpr (integrableOn_const f)
  have it : Integrable t := (iy.const_mul _).add iq
  have y0 (x : X) : 0 ≤ y x := integral_nonneg (fun _ => s.nonneg _)
  have q0 (x : X) : 0 ≤ q x := indicator_nonneg (fun _ _ => w.b) _
  have a0 := mul_nonneg w.a (norm_nonneg z)
  have t0 (x : X) : 0 ≤ t x := add_nonneg (mul_nonneg a0 (y0 x)) (q0 x)
  have bound : ∀ᵐ x ∂volume, p.value (k.strain u (z,x)) ≤ t x := by
    filter_upwards [g] with x hx
    by_cases h : x ∈ s.hit z
    · apply le_add_of_nonneg_of_le (mul_nonneg a0 (y0 x))
      simpa only [q, indicator_of_mem h] using w.cap (k.strain u (z,x))
    · apply le_add_of_le_of_nonneg _ (q0 x)
      rw [mul_assoc]
      refine (w.tangent _).trans (mul_le_mul_of_nonneg_left ?_ w.a)
      unfold Interaction.strain
      rw [he]
      exact hx h
  have ms : Measurable (field u) := (Lp.stronglyMeasurable u).measurable.indicator hD
  have me : Measurable (fun x => p.value (k.strain u (z,x))) := by
    have hc : Continuous p.value := continuous_iff_continuousAt.mpr
      (fun r => (p.derivative r).continuousAt)
    have hd : StronglyMeasurable (fun _ : X => k.e z) := stronglyMeasurable_const
    exact hc.measurable.comp ((hd.inner (𝕜 := ℝ)
      ((ms.comp (measurable_id.add_const z)).sub ms).stronglyMeasurable).measurable.div_const (Real.sqrt ‖z‖))
  have i : Integrable (fun x => p.value (k.strain u (z,x))) := by
    apply it.mono' me.aestronglyMeasurable
    filter_upwards [bound] with x hx
    rwa [Real.norm_of_nonneg (p.nonneg _)]
  refine (integral_mono_ae i.integrableOn it.integrableOn (ae_restrict_of_ae bound)).trans
    ((setIntegral_le_integral it (.of_forall t0)).trans ?_)
  unfold t
  rw [integral_add (iy.const_mul _) iq, integral_const_mul]
  have eqy : (∫ x, y x) = ∫ x, s.strainSq x := (s.average z).2
  have eqq : (∫ x, q x) = volume.real (s.hit z) * w.B := by
    unfold q
    rw [integral_indicator m, setIntegral_const, smul_eq_mul]
  rw [eqy, eqq]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right a w.b)).trans_eq (by unfold budget; ring)

/-- Integrate with respect to the physical bond measure. The right-hand
side contains no inverse power of the horizon after normalization. -/
theorem upper (hD : MeasurableSet D) (S : Set X) (k : Interaction X V) (he : k.e = e)
    (r : Radial) (hm : k.m = r.measure X) :
    p.energy (k.operator hD S) u ≤
      volume.real (Metric.ball (0 : X) r.ε) * (r.factor * r.upper * (s.budget w * r.ε)) := by
  let f (q : X × X) := p.value (k.strain u q)
  let y (z : X) := ∫ x in S, f (z,x)
  let := k.sfinite
  have h := (k.estimate hD S u).1
  have i : Integrable f (k.measure S) := by
    have c : Continuous p.value := continuous_iff_continuousAt.mpr
      (fun x => (p.derivative x).continuousAt)
    have j := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
    apply (j.const_mul w.A).mono' (c.comp_aestronglyMeasurable h.aestronglyMeasurable)
    refine .of_forall fun q => ?_
    rw [Real.norm_of_nonneg (p.nonneg _)]
    exact w.tangent _
  have iy : Integrable y (r.measure X) := by
    rw [← hm]
    exact i.integral_prod_left
  have ht : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : X) r.ε), r.density X z < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  unfold Radial.measure at iy
  rw [integrable_withDensity_iff_integrable_smul' (r.measurable X) ht] at iy
  rw [k.energy hD S p]
  change (∫ q, f q ∂k.m.prod (volume.restrict S)) ≤ _
  rw [integral_prod _ i]
  change (∫ z, y z ∂k.m) ≤ _
  rw [hm, Radial.measure, integral_withDensity_eq_integral_toReal_smul (r.measurable X) ht]
  let C := r.factor * r.upper * (s.budget w * r.ε)
  have ic : IntegrableOn (fun _ => C) (Metric.ball (0 : X) r.ε) :=
    integrableOn_const measure_ball_lt_top.ne
  suffices (∫ z in Metric.ball (0 : X) r.ε, (r.density X z).toReal • y z) ≤
      ∫ _ in Metric.ball (0 : X) r.ε, C by
    rwa [setIntegral_const, smul_eq_mul] at this
  apply integral_mono_ae iy ic
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (s.row w hD S k he)] with z hz hrow
  rw [Metric.mem_ball, dist_zero_right] at hz
  have b := r.magnitude (‖z‖ / r.ε)
    ⟨div_nonneg (norm_nonneg _) r.radius.le, (div_le_one r.radius).mpr hz.le⟩
  rw [Radial.density, ENNReal.toReal_ofReal (mul_nonneg r.scale.le b.1), smul_eq_mul]
  apply mul_le_mul_of_nonneg_left
    (hrow.trans (mul_le_mul_of_nonneg_left hz.le (s.positive w)))
    (mul_nonneg r.scale.le b.1) |>.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b.2 r.scale.le)
    (mul_nonneg (s.positive w) r.radius.le)

end SegmentBound

end NonLocalLib.Application.P18P19.BondFlow

end
