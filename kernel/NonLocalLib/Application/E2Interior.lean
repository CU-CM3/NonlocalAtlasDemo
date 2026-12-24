module

public import NonLocalLib.Application.E1Interior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E2 · Local boundedness without a symmetry assumption

Di Castro, Kuusi and Palatucci, 2014, Theorem 2.4, PDF p. 8.
SHA256 a12ff111cc3756395ae21170d4ff478b747f3e4bb779dc9f4d54bf430dcdb251.

Definition 2.1 uses the bilinear pairing in both directions. The
antisymmetric part cancels for that pairing. Integrability of both terms
is checked before averaging. We use p > 1, in agreement with (2.1)
and the exponent 1/(p−1) in (2.10).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2Interior
open MeasureTheory Real Set Filter Metric NonLocalLib.Kernel
open E12Energy E1InteriorSupport E1InteriorCutoff E1InteriorEnergy
open TestSplit Caccioppoli

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
    {u η : E → ℝ} {K : E → E → ℝ} {s p a l Λ : ℝ}

def average (K : E → E → ℝ) (x y : E) := (K x y + K y x)/2

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem symmetry (K : E → E → ℝ) (x y : E) : average K y x = average K x y := by
  rw [average,average,add_comm]

omit [Nontrivial E] [BorelSpace E] in
theorem paired (hp : 1 < p) (hu : Space μ p a u) (hη : Space μ p a η)
    (hk : Upper μ a Λ K) :
    (∫ z, test (average K) (gradient p u) η z ∂μ.prod μ) =
      ∫ z, test K (gradient p u) η z ∂μ.prod μ := by
  let F := test K (gradient p u) η
  have hf : Integrable F (μ.prod μ) :=
    test_int hp hu hη hk hu.measurable (fun x y => rfl)
  have hg : Integrable (F ∘ Prod.swap) (μ.prod μ) := hf.swap
  have he : test (average K) (gradient p u) η =
      fun z => (F z + (F ∘ Prod.swap) z)/2 := by
    funext z
    rcases z with ⟨x,y⟩
    simp only [test,average,F,gradient,Function.comp_apply,Prod.swap_prod_mk]
    rw [PowerTest.swap p (u x) (u y)]
    ring
  have hs : (∫ z, (F ∘ Prod.swap) z ∂μ.prod μ) = ∫ z, F z ∂μ.prod μ :=
    integral_prod_swap F
  rw [he,integral_div,integral_add hf hg,hs]
  unfold F
  ring

omit [Nontrivial E] [BorelSpace E] in
theorem transformed (hp : 1 < p) (hu : Space μ p a u) (hk : Upper μ a Λ K)
    (hl : ∀ᵐ z ∂μ.prod μ, l * radial a (z.1-z.2) ≤ K z.1 z.2)
    (hw : Subsolution μ Ω p a K u) :
    Subsolution μ Ω p a (average K) u ∧ Upper μ a Λ (average K) ∧
      ∀ᵐ z ∂μ.prod μ, l * radial a (z.1-z.2) ≤ average K z.1 z.2 := by
  have upper := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hk.bound
  have lower := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hl
  refine ⟨?_,⟨hk.constant,?_,?_,?_⟩,?_⟩
  · intro ψ hψ hf ht hn
    rw [paired hp hu hψ hk]
    exact hw ψ hψ hf ht hn
  · exact (hk.meas.add (hk.meas.comp measurable_swap)).div_const 2
  · intro x y
    exact div_nonneg (add_nonneg (hk.pos x y) (hk.pos y x)) (by norm_num)
  · filter_upwards [hk.bound,upper] with z ha hb
    change K z.2 z.1 ≤ Λ * radial a (z.2-z.1) at hb
    have he : radial a (z.2-z.1) = radial a (z.1-z.2) := by
      unfold radial
      rw [norm_sub_rev]
    rw [he] at hb
    unfold average
    linarith only [ha,hb]
  · filter_upwards [hl,lower] with z ha hb
    change l * radial a (z.2-z.1) ≤ K z.2 z.1 at hb
    have he : radial a (z.2-z.1) = radial a (z.1-z.2) := by
      unfold radial
      rw [norm_sub_rev]
    rw [he] at hb
    unfold average
    linarith only [ha,hb]

/-- Preserve the unit coefficient of the tail from E1. -/
theorem directional (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (hΛ : 0 ≤ Λ) :
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (r δ : ℝ),
      0 < r → ball o r ⊆ Ω → δ ∈ Ioc (0:ℝ) 1 →
      Space μ p (order E s p) u → Subsolution μ Ω p (order E s p) K u →
      Upper μ (order E s p) Λ K →
      (∀ᵐ z ∂μ.prod μ, l * radial (order E s p) (z.1-z.2) ≤ K z.1 z.2) →
      ∀ᵐ x ∂μ.restrict (ball o (r/2)),
        u x ≤ δ * Tail μ p (s*p) u o r +
          C * δ^(-((p-1)*dim E/(s*p^2))) * E1Interior.mean μ u p o r := by
  obtain ⟨C,hC,he⟩ := E1Interior.interior μ hp hs hl hΛ
  refine ⟨C,hC,?_⟩
  intro Ω K u o r δ hr hΩ hδ hu hw hk he'
  obtain ⟨hv,hU,hL⟩ := transformed hp hu hk he' hw
  exact he Ω (average K) u o r δ hr hΩ hδ hu hv hU (symmetry K) hL

-- claim: E2-t2-4@2
/-- Formula (2.12) for p > 1 and the ordered bounds 0 < l ≤ Λ.
The weak test inequality only needs compact nonnegative Sobolev
tests inside the domain. The essential upper bound is taken on the
half ball and the positive-part mean on the original ball. -/
theorem boundedness (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (hΛ : l ≤ Λ) :
    ∃ C ≥ (1:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (r δ : ℝ),
      0 < r → ball o r ⊆ Ω → δ ∈ Ioc (0:ℝ) 1 →
      Space μ p (order E s p) u → Subsolution μ Ω p (order E s p) K u →
      Measurable (fun z : E × E => K z.1 z.2) → (∀ x y, 0 ≤ K x y) →
      (∀ᵐ z ∂μ.prod μ, l ≤ K z.1 z.2 * ‖z.1-z.2‖^(order E s p) ∧
        K z.1 z.2 * ‖z.1-z.2‖^(order E s p) ≤ Λ) →
      ∀ᵐ x ∂μ.restrict (ball o (r/2)),
        u x ≤ C * δ * Tail μ p (s*p) u o r +
          C * δ^(-((p-1)*dim E/(s*p^2))) *
          ((∫ y in ball o r, max (u y) 0 ^ p ∂μ) / μ.real (ball o r))^p⁻¹ := by
  obtain ⟨A,hA,h⟩ := directional μ hp hs hl (hl.le.trans hΛ)
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro Ω K u o r δ hr hΩ hδ hu hw hm hn hb
  have ha : 0 < order E s p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (mul_pos hs.1 (zero_lt_one.trans hp))
  have hK : Upper μ (order E s p) Λ K :=
    ⟨hl.le.trans hΛ,hm,hn,hb.mono fun _ hxy => (E1Interior.compare hl ha hxy).2⟩
  have he := h Ω K u o r δ hr hΩ hδ hu hw hK
    (hb.mono fun _ hxy => (E1Interior.compare hl ha hxy).1)
  have hm' := E1Interior.mean_nn μ u p o hr
  rw [E1Interior.mean_eq μ u p o hr] at he hm'
  filter_upwards [he] with x hx
  apply hx.trans
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hδ.1.le (le_max_left _ _))
      (tail_nonneg μ _ _ _ _ hr))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (rpow_nonneg hδ.1.le _)) hm')

#print axioms boundedness

end NonLocalLib.Application.E2Interior
