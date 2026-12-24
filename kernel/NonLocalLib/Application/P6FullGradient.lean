module

public import NonLocalLib.Application.P6FractionalSpace
public import NonLocalLib.Application.P6Resonance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P6 · From the ordinary two-sided integral to the smooth graph

Du and Tian, arXiv:1710.05119v1 (2017), §3, equations (3.1)–(3.5),
§5, Theorem 4. The original increment is absolutely integrable even
for the singular power law. No principal-value interpretation is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set NonLocalLib.Kernel.Periodic
open AddCircle (haarAddCircle)

local instance period_full_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable {δ ε c α : ℝ} {ρ : ℝ → ℝ} {u : Torus → ℂ}

theorem full_gradient (H : Profile ρ) (hd : 0 < δ) (hu : Continuous u)
    (hs : ContDiff ℝ 1 (fun r : ℝ => u (r:Torus))) (x : Torus) :
    IntervalIntegrable (Resonance.increment (scaled ρ δ) u x) volume (-δ) δ ∧
    Resonance.fullGradient δ (scaled ρ δ) u x = gradient δ (scaled ρ δ) u x := by
  obtain ⟨C,hC⟩ := difference_bound δ hs
  have hD (z : ℝ) (hz : z ∈ Ioc (0:ℝ) δ) (y : Torus) :
      ‖u (y+(z:Torus)) - u y‖ ≤ C*z := by
    have h := hC (y+((z/2:ℝ):Torus)) (z/2) ⟨half_pos hz.1,(half_lt_self hz.1).le.trans hz.2⟩
    rw [add_sub_cancel_right,add_assoc,← AddCircle.coe_add,add_halves,show 2*(z/2)=z by ring] at h
    exact h
  have hi (f : ℝ → ℂ) (hf : Continuous f)
      (hb : ∀ z ∈ Ioc (0:ℝ) δ, ‖f z‖ ≤ C*z) :
      IntervalIntegrable (fun z => ((scaled ρ δ z / z:ℝ):ℂ) * f z) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le]
    have hr := (H.halfMass hd).finite
    apply (hr.mul_const (C:ℝ)).mono'
    · have hm := hr.aestronglyMeasurable.aemeasurable.div measurable_id.aemeasurable
      exact ((Complex.continuous_ofReal.measurable.comp_aemeasurable hm).mul
        hf.measurable.aemeasurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hq := div_nonneg ((H.halfMass hd).nonneg z hz) hz.1.le
    have hp := hz.1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left (hb z hz) hq).trans_eq (by field_simp)
  let q := scaled ρ δ
  have he := H.scaled_even δ
  have ip : IntervalIntegrable (Resonance.increment q u x) volume 0 δ :=
    hi (fun z => u (x+(z:Torus)) - u x) (by fun_prop) (fun z hz => hD z hz x)
  let r := fun z : ℝ => Resonance.increment q u x (-z)
  have ir : IntervalIntegrable r volume 0 δ := by
    have eq : r = fun z => ((q z / z:ℝ):ℂ) * (u x - u (x - (z:Torus))) := by
      funext z
      simp only [r,Resonance.increment,q,he z,div_neg,AddCircle.coe_neg,Complex.ofReal_neg,
        sub_eq_add_neg]
      ring
    rw [eq]
    apply hi _ (by fun_prop)
    intro z hz
    simpa only [sub_add_cancel] using hD z hz (x - (z:Torus))
  have im : IntervalIntegrable (Resonance.increment q u x) volume (-δ) 0 := by
    simpa [r] using (ir.comp_sub_left 0).symm
  have ie : (∫ z in (0:ℝ)..δ, r z) = ∫ z in (-δ)..0, Resonance.increment q u x z := by
    rw [show r = fun z => Resonance.increment q u x (-z) from rfl,
      intervalIntegral.integral_comp_neg,neg_zero]
  refine ⟨im.trans ip,?_⟩
  rw [Resonance.fullGradient,← intervalIntegral.integral_add_adjacent_intervals im ip,← ie,
    ← intervalIntegral.integral_add ir ip,intervalIntegral.integral_of_le hd.le,gradient,
    Stencil.action]
  apply integral_congr_ae
  filter_upwards with z
  simp only [r,q,Resonance.increment,he z,div_neg,AddCircle.coe_neg,Complex.ofReal_neg,
    id,odd_sample,sub_eq_add_neg]
  ring

#print axioms full_gradient

def originalGraph (δ : ℝ) (ρ : ℝ → ℝ) : Set (Fields × Fields) :=
  {p | ∃ u : Torus → ℂ, Continuous u ∧
    (∀ j : ℕ, ContDiff ℝ j (fun r : ℝ => u (r:Torus))) ∧
    (∫ t, u t ∂haarAddCircle) = 0 ∧
    (∀ x, IntervalIntegrable (Resonance.increment (scaled ρ δ) u x) volume (-δ) δ) ∧
    (p.1 : Torus → ℂ) =ᵐ[haarAddCircle] u ∧
    (p.2 : Torus → ℂ) =ᵐ[haarAddCircle] Resonance.fullGradient δ (scaled ρ δ) u}

lemma original_eq (H : Profile ρ) (hd : 0 < δ) :
    originalGraph δ ρ = smoothGraph δ ρ := by
  ext p
  constructor
  · rintro ⟨u,hu,hs,hm,_,hx,hy⟩
    exact ⟨u,hu,hs,hm,hx,hy.trans (Filter.Eventually.of_forall
      (fun x => (full_gradient H hd hu (hs 1) x).2))⟩
  · rintro ⟨u,hu,hs,hm,hx,hy⟩
    exact ⟨u,hu,hs,hm,fun x => (full_gradient H hd hu (hs 1) x).1,hx,
      hy.trans (Filter.Eventually.of_forall
      (fun x => (full_gradient H hd hu (hs 1) x).2.symm))⟩

open Filter Topology
open Complex (I)
open scoped Real

-- claim: P6-result-2@1
/-- The Fourier coefficient of the original two-sided gradient on the
closed smooth graph. The normalization yields the limit for each fixed
integer mode as the positive horizon tends to zero. -/
theorem originalMultiplierAndLimit (H : Profile ρ) (n : ℤ) :
    (∀ δ > 0, ∀ p ∈ closure (originalGraph δ ρ),
      AddCircle.fourierCoeff (p.2 : Torus → ℂ) n =
        I * factor δ (scaled ρ δ) n * AddCircle.fourierCoeff (p.1 : Torus → ℂ) n) ∧
    Tendsto (fun δ => factor δ (scaled ρ δ) n) (𝓝[>] 0) (𝓝 (2 * π * n)) := by
  refine ⟨?_,(modeAndLimit H n).2⟩
  intro δ hd p hp
  rw [original_eq H hd] at hp
  exact closure_coefficient H hd n (closure_mono smooth_subset hp)

-- claim: P6-result-5@1
/-- Theorem 3. On the mean-zero completion one constant works for every
horizon in (0,D]. No lower cutoff on the horizon is imposed. -/
theorem originalPoincare (H : Singular ρ ε c α) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ > 0, δ ≤ D → ∀ p ∈ closure (originalGraph δ ρ),
      (∫ x, ‖p.1 x‖ ^ 2 ∂haarAddCircle) ≤ C * (∫ x, ‖p.2 x‖ ^ 2 ∂haarAddCircle) := by
  obtain ⟨C,hC,h⟩ := poincare H hD
  refine ⟨C,hC,?_⟩
  intro δ hd hδ p hp
  rw [original_eq H.toProfile hd] at hp
  exact h δ hd hδ p (closure_mono smooth_subset hp) (mean_zero hp)

-- claim: P6-result-6@2
/-- Theorem 4. At a fixed positive horizon the periodic Sobolev domain
uses the zero-mean convention of p. 8. The closed graph determines a unique
gradient and gives both directions of the norm comparison. -/
theorem originalSobolev (H : Singular ρ ε c α) (hd : 0 < δ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x : Fields,
      ((∃! y : Fields, (x,y) ∈ closure (originalGraph δ ρ)) ↔
        (∫ t, x t ∂haarAddCircle) = 0 ∧ Summable (weight α x)) ∧
      ∀ y : Fields, (x,y) ∈ closure (originalGraph δ ρ) →
        A * sobolevSq α x ≤ graphSq x y ∧ graphSq x y ≤ B * sobolevSq α x := by
  rw [original_eq H.toProfile hd]
  exact sobolev H hd

#print axioms originalMultiplierAndLimit
#print axioms originalPoincare
#print axioms originalSobolev

end NonLocalLib.Application.P6.Scaling
