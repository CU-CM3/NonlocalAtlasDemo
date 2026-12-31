module

public import NonLocalLib.Application.G5SliceTest
public import NonLocalLib.Application.G6CloudSampling
public import NonLocalLib.Kernel.RadialMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, the first moment and the continuum lower bound

Fatou's inequality allows separate subsequences for each direction. The radial coefficient uses the absolute projection in equation (6).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

variable {w : ℕ → E → ℝ} {ι : ℕ → ℕ} {e : E}
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
open NonLocalLib.Kernel.BondScale

def sliceCost (D : Set E) (ρ : E → ℝ) (η : ℝ → ℝ) (w : ℕ → E → ℝ) (ε : ℕ → ℝ)
    (n : ℕ) (z : E) := ENNReal.ofReal (η ‖z‖ * sliceOne D ρ (w n) (ε n) z)

def lowOne (D : Set E) (ρ : E → ℝ) (η : ℝ → ℝ) (w : ℕ → E → ℝ) (ε : ℕ → ℝ)
    (z : E) := liminf (fun n => sliceCost D ρ η w ε n z) atTop

def lowerOne (μ : Measure E) (η : ℝ → ℝ) (w : ℕ → E → ℝ) (ε : ℕ → ℝ) :=
  liminf (fun n => ENNReal.ofReal (eng η μ (finrank ℝ E) 1 (ε n) (w n))) atTop

theorem fatou_one (h : DensityDomain D μ ρ a b) (hp : Profile η) (S : OneSequence D u w ε) :
    AEMeasurable (lowOne D ρ η w ε) volume ∧
      (∫⁻ z, lowOne D ρ η w ε z) ≤ lowerOne μ η w ε := by
  have hx (n : ℕ) := slices_one h hp (S.pos n) (from_volume h (S.finite n)).1
  have hm (n : ℕ) : AEMeasurable (sliceCost D ρ η w ε n) volume :=
    (hx n).1.aemeasurable.ennreal_ofReal
  refine ⟨AEMeasurable.liminf hm,(lintegral_liminf_le' (u:=atTop) hm).trans_eq ?_⟩
  unfold lowerOne
  refine congrArg (fun F : ℕ → ℝ≥0∞ => liminf F atTop) (funext fun n => ?_)
  rw [(hx n).2]
  exact (ofReal_integral_eq_lintegral_ofReal (hx n).1 (Eventually.of_forall fun z =>
    mul_nonneg (hp.nonneg _) (slice_nn h _ _ _))).symm

omit [IsFiniteMeasure μ] in
theorem low_tests (h : DensityDomain D μ ρ a b) (S : OneSequence D u w ε)
    (hz : 0 < η ‖z‖) (hl : lowOne D ρ η w ε z ≠ ⊤) :
    ∀ f, Admissible D (sqWeight D ρ) f →
      |action u z f| ≤ (lowOne D ρ η w ε z).toReal / η ‖z‖ := by
  obtain ⟨φ,hφ,hφ'⟩ := exists_seq_tendsto_liminf (f:=atTop)
    (u:=fun n => sliceCost D ρ η w ε n z)
  have ht := ((ENNReal.tendsto_toReal hl).comp hφ).div_const (η ‖z‖)
  have he : Tendsto (fun n => sliceOne D ρ ((w ∘ φ) n) ((ε ∘ φ) n) z)
      atTop (𝓝 ((lowOne D ρ η w ε z).toReal / η ‖z‖)) := by
    refine ht.congr fun n => ?_
    simp only [Function.comp_apply,sliceCost,ENNReal.toReal_ofReal
      (mul_nonneg hz.le (slice_nn h _ _ _)),mul_div_cancel_left₀ _ hz.ne']
  exact fun _ ht => test_limit h (S.pick hφ') he ht

theorem bv_from_liminf (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (S : OneSequence D u w ε) (hl : lowerOne μ η w ε ≠ ⊤) :
    ∃ ν g, BVData D u ν g := by
  obtain ⟨hm,he⟩ := fatou_one h hp S
  obtain ⟨c,hc,hc'⟩ := positive_core hp
  refine bv_from_tests h.domain.measurableSet S.target (all_good_directions S.target hc ?_)
  filter_upwards [ae_lt_top' hm (ne_top_of_le_ne_top hl he)] with z hz
  intro h1
  exact good_bound h (low_tests h S (hc'.trans_le (hp.decreasing h1)) hz.ne)

omit [IsFiniteMeasure μ] in
theorem directional_floor_one (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (S : OneSequence D u w ε) (hg : BVData D u ν g) (z : E) :
    ENNReal.ofReal (η ‖z‖ * directionMass D ρ ν g z) ≤ lowOne D ρ η w ε z := by
  by_cases hz : 0 < η ‖z‖
  · by_cases hl : lowOne D ρ η w ε z = ⊤
    · rw [hl]; exact le_top
    have hb := dual_bound h hg (low_tests h S hz hl)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_toReal_le
    rw [mul_comm]
    exact (le_div_iff₀ hz).mp hb
  rw [le_antisymm (le_of_not_gt hz) (hp.nonneg _),zero_mul,ENNReal.ofReal_zero]
  exact bot_le

#print axioms fatou_one
#print axioms low_tests
#print axioms bv_from_liminf
#print axioms directional_floor_one

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

variable {w : ℕ → E → ℝ} {ι : ℕ → ℕ} {e : E}
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy

open scoped InnerProductSpace
open NonLocalLib.Kernel.BondScale

def firstMoment (η : ℝ → ℝ) (d : ℕ) := IntegrableOn (fun r : ℝ => r^d * η r) (Ioi 0)

def tension (η : ℝ → ℝ) (e : E) := ∫ z, η ‖z‖ * |⟪z,e⟫|

theorem moment_int [Nontrivial E] (hm : firstMoment η (finrank ℝ E)) :
    Integrable (fun z : E => ‖z‖ * η ‖z‖) vol := by
  have hd : 1 ≤ finrank ℝ E := finrank_pos
  have he : finrank ℝ E - 1 + 1 = finrank ℝ E := by omega
  apply (integrable_fun_norm_addHaar volume (f:=fun r => r * η r)).mpr
  unfold firstMoment at hm
  simpa only [smul_eq_mul,← mul_assoc,← pow_succ,he] using hm

theorem projection_int [Nontrivial E] (hp : Profile η) (hm : firstMoment η (finrank ℝ E))
    (e : E) : Integrable (fun z : E => η ‖z‖ * |⟪z,e⟫|) vol := by
  refine ((moment_int (E:=E) hm).mul_const ‖e‖).mono'
    ((hp.decreasing.measurable.comp measurable_id.norm).aestronglyMeasurable.mul
      (continuous_id.inner continuous_const).abs.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg _) (abs_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z e) (hp.nonneg _)).trans_eq (by ring)

theorem tension_pos [Nontrivial E] (hp : Profile η) (hm : firstMoment η (finrank ℝ E))
    (he : ‖e‖ = 1) : 0 < tension η e := by
  obtain ⟨c,hc,hc'⟩ := positive_core hp
  apply (integral_pos_iff_support_of_nonneg (fun _ =>
    mul_nonneg (hp.nonneg _) (abs_nonneg _)) (projection_int hp hm e)).mpr
  let U := ball (0:E) c ∩ {z | 0 < ⟪z,e⟫}
  have ho : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const
    (continuous_id.inner continuous_const))
  have hn : U.Nonempty := by
    refine ⟨(c/2) • e,?_,?_⟩
    · rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_of_nonneg
        (half_pos hc).le]
      linarith
    · change 0 < ⟪(c/2) • e,e⟫
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
      exact half_pos hc
  refine (ho.measure_pos volume hn).trans_le (measure_mono fun z hz => ?_)
  exact (mul_pos (hc'.trans_le (hp.decreasing
    (by simpa using (mem_ball.mp hz.1).le : ‖z‖ ≤ c))) (abs_pos.mpr (ne_of_gt hz.2))).ne'

theorem tension_same (η : ℝ → ℝ) {v : E} (he : ‖v‖ = ‖e‖) :
    tension η v = tension η e := by
  let R := (ℝ ∙ (v-e))ᗮ.reflection
  have hR : R v = e := Submodule.reflection_sub he
  have hm : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  unfold tension
  rw [← R.measurePreserving.integral_comp hm (fun z => η ‖z‖ * |⟪z,e⟫|)]
  apply integral_congr_ae
  filter_upwards with z
  rw [R.norm_map,← hR,R.inner_map_map]

theorem tension_scale (η : ℝ → ℝ) (he : ‖e‖ = 1) (v : E) :
    tension η v = tension η e * ‖v‖ := by
  by_cases hv : v = 0
  · simp [tension,hv]
  have hn := norm_pos_iff.mpr hv
  have hu : ‖‖v‖⁻¹ • v‖ = ‖e‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne',he]
  rw [← tension_same η hu,tension,tension,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hn)]
  field_simp

#print axioms moment_int
#print axioms projection_int
#print axioms tension_pos
#print axioms tension_same
#print axioms tension_scale

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

variable {w : ℕ → E → ℝ} {ι : ℕ → ℕ} {e : E}
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
open NonLocalLib.Kernel.CellAverage

omit [IsFiniteMeasure μ] in
theorem angular_one_joint (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hm : firstMoment η (finrank ℝ E)) (hg : Integrable g ν) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (fun z x : E => η ‖z‖ * (sqWeight D ρ x * |⟪z,g x⟫|)))
      ((vol).prod ν) := by
  let := h.nontrivial
  have hi := moment_int (E:=E) hm
  have hj := weight_integrable h hg.norm
  have hz : AEStronglyMeasurable (fun z : E × E => ⟪z.1,g z.2⟫) ((vol).prod ν) :=
    measurable_fst.aestronglyMeasurable.inner hg.aestronglyMeasurable.comp_snd
  refine (hi.mul_prod hj).mono' ?_ ?_
  · have hq : Measurable (fun p : E × E => η ‖p.1‖) := hp.decreasing.measurable.comp measurable_fst.norm
    exact hq.aestronglyMeasurable.mul
      (((h.cut.comp measurable_snd).pow_const 2).aestronglyMeasurable.mul hz.norm)
  · filter_upwards with p
    change ‖η ‖p.1‖ * ((D.indicator ρ p.2)^2 * |⟪p.1,g p.2⟫|)‖ ≤
      ‖p.1‖ * η ‖p.1‖ * ((D.indicator ρ p.2)^2 * ‖g p.2‖)
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg _) (mul_nonneg (sq_nonneg _) (abs_nonneg _)))]
    have ht := abs_real_inner_le_norm p.1 (g p.2)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      (hp.nonneg _)).trans_eq (by ring)

omit [IsFiniteMeasure μ] in
theorem angular_one (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hm : firstMoment η (finrank ℝ E)) (he : ‖e‖ = 1) (hg : Integrable g ν) [IsFiniteMeasure ν] :
    Integrable (fun z => η ‖z‖ * directionMass D ρ ν g z) volume ∧
      (∫ z, η ‖z‖ * directionMass D ρ ν g z) = tension η e * mass D ρ ν g := by
  have hi := angular_one_joint h hp hm hg
  unfold directionMass
  simp_rw [← integral_const_mul]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,mass,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ z, η ‖z‖ * (sqWeight D ρ x * |⟪z,g x⟫|)) =
    tension η e * (sqWeight D ρ x * ‖g x‖)
  simp_rw [mul_left_comm (η _) (sqWeight D ρ x)]
  rw [integral_const_mul,← show tension η (g x) = ∫ z, η ‖z‖ * |⟪z,g x⟫| from rfl,
    tension_scale η he]
  ring

/-- The surface tension multiplied by the weighted variation of the
zero-extended representative. Only interior tests enter the variation. -/
def limitTV (D : Set E) (μ : Measure E) (ρ : E → ℝ) (c : ℝ) (u : E → ℝ) :=
  ENNReal.ofReal c * variation D (sqWeight D ρ) (rep D μ u)

theorem lower_bound_one (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hm : firstMoment η (finrank ℝ E)) (he : ‖e‖ = 1)
    (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (hu : MemLp u 1 μ) (hw : ∀ n, MemLp (w n) 1 μ)
    (hc : Tendsto (fun n => error μ 1 (w n) u) atTop (𝓝 0)) :
    limitTV D μ ρ (tension η e) u ≤ lowerOne μ η w ε := by
  let W := fun n => rep D μ (w n)
  have heq : lowerOne μ η W ε = lowerOne μ η w ε := by
    have eq (n : ℕ) : eng η μ (finrank ℝ E) 1 (ε n) (W n) =
        eng η μ (finrank ℝ E) 1 (ε n) (w n) :=
      finite_energy_congr _ _ _ _ _ _ (same h (hw n))
    unfold lowerOne
    simp_rw [eq]
  rw [← heq]
  by_cases hh : lowerOne μ η W ε = ⊤
  · rw [hh]; exact le_top
  have S := one_sequence h hε ht hu hw hc
  obtain ⟨ν,g,hg⟩ := bv_from_liminf h hp S hh
  have := hg.finite
  have := h.nontrivial
  obtain ⟨hi,ha⟩ := angular_one h hp hm he hg.mem
  have hn : 0 ≤ᵐ[volume] (fun z => η ‖z‖ * directionMass D ρ ν g z) :=
    Eventually.of_forall fun _ => mul_nonneg (hp.nonneg _)
      (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
  rw [limitTV,variation_formula h S.target hg,
    ← ENNReal.ofReal_mul (tension_pos hp hm he).le,← ha,ofReal_integral_eq_lintegral_ofReal hi hn]
  exact (lintegral_mono (directional_floor_one h hp S hg)).trans (fatou_one h hp S).2

#print axioms angular_one_joint
#print axioms angular_one
#print axioms lower_bound_one

end NonLocalLib.Application.G5.Variation
