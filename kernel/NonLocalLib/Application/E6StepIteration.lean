module

public import NonLocalLib.Application.E6StepBarrier
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E6 · Passage from the actual Euler grid to the smoothing bound

The p-moment estimate holds at every single step. It supplies the
same rate for all points of the grid. The final point is bounded by
a constant independent of the initial essential supremum. Passage
to an L¹ limit uses an almost-everywhere convergent subsequence.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6StepIteration
open MeasureTheory Filter Topology Set Real E6Mild E6MildTests
open E6StepMoment E6StepRows E6StepBarrier E6Coercivity E6Dissipation
open NonLocalLib.Kernel.ContractiveExtension
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {κ : Measure (X × X)} {p m h B σ c : ℝ}

theorem initial_finite (hp : 1 ≤ p) (u : bounded ν) :
    Integrable (fun x => |u.val x|^p) ν := by
  obtain ⟨B,_,hB⟩ := E6StepMoment.bound u
  exact finite_power hp (L1.integrable_coeFn _) hB

theorem moments {J : Resolver ν} (hJ : Stationary ν κ m J)
    (hm : 0 < m) (hp : 1 ≤ p) (hh : 0 < h) (f : bounded ν) (j : ℕ) :
    mass ν p ((J h)^[j] f).val ≤ mass ν p f.val := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let u := (J h)^[j] f
    obtain ⟨G,hG⟩ := hJ h hh u
    obtain ⟨_,_,hu⟩ := E6StepMoment.bound u
    obtain ⟨_,_,hv⟩ := E6StepMoment.bound (J h u)
    exact (decrease hG (L1.integrable_coeFn _) hm hh hp hv hu).trans ih

theorem zero_bound (hp : 1 ≤ p) (u : bounded ν) (hz : mass ν p u.val ≤ 0)
    (hB : 0 ≤ B) : Cap ν u.val B := by
  have hn : ∀ᵐ x ∂ν, 0 ≤ |u.val x|^p := Eventually.of_forall fun _ => by positivity
  have he := le_antisymm hz (integral_nonneg_of_ae hn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (initial_finite hp u)).mp he] with x hx
  by_contra! h
  exact (rpow_pos_of_pos (hB.trans_lt h) p).ne' hx

theorem closed {g : ℕ → Lp ℝ 1 ν} {u : Lp ℝ 1 ν} (h : Tendsto g atTop (𝓝 u))
    (hb : ∀ᶠ n in atTop, Cap ν (g n) B) : Cap ν u B := by
  obtain ⟨s,hs,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.tendsto_atTop.eventually hb)
  have hv : ∀ᵐ x ∂ν, ∀ n : ℕ, N ≤ n → |g (s n) x| ≤ B := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    exact hN n
  filter_upwards [hv,he] with x hx ht
  exact le_of_tendsto ht.abs (eventually_atTop.mpr ⟨N,hx⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {J : Resolver μ} {f : bounded μ}

theorem grid (hm : 0 < m) (hp : 1 ≤ p) (hσ : 0 < σ) (hc : 0 < c)
    (hβ : 0 < decay E m p σ) (hJ : Stationary μ (jumps μ σ c) m J)
    (hh : 0 < h) (hB : 0 < B) (hf : Cap μ f.val B) (hM : 0 < mass μ p f.val)
    (hsmall : h * rate μ m p σ c (mass μ p f.val) * B^(decay E m p σ) ≤ 1) (j : ℕ) :
    Cap μ ((J h)^[j] f).val
      (barrier (decay E m p σ) (rate μ m p σ c (mass μ p f.val)) h B j) := by
  have hD := rate_pos μ hm hc hM p σ
  induction j with
  | zero =>
    rw [start hβ hB]
    exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let u := (J h)^[j] f
    obtain ⟨G,hG⟩ := hJ h hh u
    exact E6StepBound.limit (zero_lt_one.trans_le hp) hσ hc hm hh
      (barrier_pos hβ hB hD hh _) hM hG (L1.integrable_coeFn _) ih
      (Lp.stronglyMeasurable (J h u).val).measurable (initial_finite hp (J h u))
      (by simpa only [Function.iterate_succ_apply',u] using moments hJ hm hp hh f (j+1))
      (advance hβ hB hD hh hsmall j)

def scale (μ : Measure E) (m p σ c : ℝ) :=
  ((coeff μ p σ (k m*c)⁻¹)⁻¹ * slope (decay E m p σ)) ^ (-(decay E m p σ)⁻¹)

def normP (μ : Measure X) (p : ℝ) (f : X → ℝ) := (mass μ p f)^p⁻¹

omit [Nontrivial E] [BorelSpace E] in
theorem scale_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hm : 0 < m)
    (hc : 0 < c) (hβ : 0 < decay E m p σ) : 0 < scale μ m p σ c := by
  have hc' := coeff_pos μ p σ (inv_pos.mpr (mul_pos (k_pos hm) hc))
  exact rpow_pos_of_pos (mul_pos (inv_pos.mpr hc') (slope_pos hβ)) _

omit [Nontrivial E] [BorelSpace E] in
theorem formula (hm : 0 < m) (hp : 1 ≤ p) (hc : 0 < c) (hβ : 0 < decay E m p σ)
    {t : ℝ≥0} (ht : 0 < t) (hM : 0 < mass μ p f.val) :
    ((t:ℝ)*rate μ m p σ c (mass μ p f.val)*slope (decay E m p σ)) ^
      (-(decay E m p σ))⁻¹ =
    scale μ m p σ c * (t:ℝ)^(-(decay E m p σ)⁻¹) *
      normP μ p f.val ^ (p * ratio E σ * (decay E m p σ)⁻¹) := by
  let A := coeff μ p σ (k m*c)⁻¹
  let M := mass μ p f.val
  let β := decay E m p σ
  let r := ratio E σ
  have hA : 0 < A := coeff_pos μ p σ (inv_pos.mpr (mul_pos (k_pos hm) hc))
  have ht' : 0 < (t:ℝ) := ht
  have hs : 0 < slope β := slope_pos hβ
  have hM' : 0 < M := hM
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have he : (t:ℝ) * rate μ m p σ c M * slope β =
      A⁻¹ * slope β * (t:ℝ) * M^(-r) := by
    rw [rate,mul_inv,rpow_neg hM'.le]
    unfold A r
    ring
  change ((t:ℝ)*rate μ m p σ c M*slope β)^(-β)⁻¹ =
    (A⁻¹*slope β)^(-β⁻¹) * (t:ℝ)^(-β⁻¹) * (M^p⁻¹)^(p*r*β⁻¹)
  rw [he,inv_neg,mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) ht'.le,← rpow_mul hM'.le,← rpow_mul hM'.le]
  congr 2
  field_simp

theorem smoothing (hm : 0 < m) (hp : 1 ≤ p) (hσ : 0 < σ) (hc : 0 < c)
    (hβ : 0 < decay E m p σ) (hJ : Stationary μ (jumps μ σ c) m J)
    {t : ℝ≥0} (ht : 0 < t) {U : Lp ℝ 1 μ}
    (h : Tendsto (fun n => ((J (width t n))^[n+1] f).val) atTop (𝓝 U)) :
    Cap μ U (scale μ m p σ c * (t:ℝ)^(-(decay E m p σ)⁻¹) *
      normP μ p f.val ^ (p * ratio E σ * (decay E m p σ)⁻¹)) := by
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  have hw (n : ℕ) : 0 < width t n :=
    div_pos (NNReal.coe_pos.mpr ht) (by positivity)
  apply closed h
  filter_upwards [fine (decay E m p σ) (rate μ m p σ c (mass μ p f.val)) B t] with n hn
  by_cases hM : 0 < mass μ p f.val
  · rw [← formula hm hp hc hβ ht hM]
    have hD := rate_pos μ hm hc hM p σ
    exact (grid hm hp hσ hc hβ hJ (hw n) hB hf hM hn (n+1)).mono fun _ hx =>
      hx.trans (finish hβ hB hD ht n)
  apply zero_bound hp _ ((moments hJ hm hp (hw n) f (n+1)).trans (not_lt.mp hM))
  have hs := scale_pos μ hm hc hβ
  have h₀ : 0 ≤ mass μ p f.val := integral_nonneg fun _ => by positivity
  unfold normP
  positivity

#print axioms smoothing

end NonLocalLib.Application.E6StepIteration
