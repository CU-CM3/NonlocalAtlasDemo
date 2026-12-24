module

public import NonLocalLib.Application.P6PowerUpper
public import NonLocalLib.Application.P6Synthesis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# P6 · Fractional Sobolev domain of the periodic gradient

Du and Tian, arXiv:1710.05119v1 (2017), §5, Theorem 4, PDF p. 12.
https://arxiv.org/pdf/1710.05119v1

The Sobolev norm uses the Fourier convention on the period-one torus.
Both norms contain the same unweighted L² summand. Constants may depend
on the fixed horizon. The mean-zero restriction is explicit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set NonLocalLib.Kernel.Periodic
open AddCircle (haarAddCircle)
local instance period_fractional_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {δ ε c α : ℝ} {ρ : ℝ → ℝ}

def weight (α : ℝ) (x : Fields) (n : ℤ) := (|(n:ℝ)| ^ α * ‖coefficients x n‖)^2
def value (ρ : ℝ → ℝ) (δ : ℝ) (x : Fields) (n : ℤ) :=
  ‖multiplied ρ δ (coefficients x) n‖^2

theorem Singular.weighted_bounds (H : Singular ρ ε c α) (hd : 0 < δ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (x : Fields) (n : ℤ),
      A * weight α x n ≤ value ρ δ x n ∧ value ρ δ x n ≤ B * weight α x n := by
  obtain ⟨a,b,ha,hb,h⟩ := H.bounds hd
  have pos (n : ℤ) (hn : 0 < n) :
      a * |(n:ℝ)| ^ α ≤ |factor δ (scaled ρ δ) n| ∧
      |factor δ (scaled ρ δ) n| ≤ b * |(n:ℝ)| ^ α := by
    have hk : 0 < (n:ℝ) := Int.cast_pos.mpr hn
    rw [abs_of_pos hk,abs_of_nonneg ((mul_nonneg ha.le
      (Real.rpow_nonneg hk.le α)).trans (h n hn).1)]
    exact h n hn
  refine ⟨a^2,b^2,sq_pos_of_pos ha,sq_pos_of_pos hb,?_⟩
  intro x n
  have all : a * |(n:ℝ)| ^ α ≤ |factor δ (scaled ρ δ) n| ∧
      |factor δ (scaled ρ δ) n| ≤ b * |(n:ℝ)| ^ α := by
    rcases lt_trichotomy n 0 with hn|hn|hn
    · simpa only [Int.cast_neg,abs_neg,factor_neg] using pos (-n) (neg_pos.mpr hn)
    · subst n
      simp [factor,sineMoment,Real.zero_rpow H.exponent.1.ne']
    · exact pos n hn
  unfold weight value multiplied
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    ← mul_pow,← mul_pow,← mul_assoc,← mul_assoc b]
  exact ⟨pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right all.1 (norm_nonneg _)) _,
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right all.2 (norm_nonneg _)) _⟩

lemma energy_sum (H : Profile ρ) (hd : 0 < δ) {x y : Fields}
    (h : (x,y) ∈ closure (testGraph δ ρ)) :
    HasSum (value ρ δ x) (∫ t, ‖y t‖^2 ∂haarAddCircle) := by
  have eq : value ρ δ x = fun n => ‖AddCircle.fourierCoeff (y : Torus → ℂ) n‖^2 := by
    funext n
    exact congrArg (fun z : ℂ => ‖z‖^2) (closure_coefficient H hd n h).symm
  rw [eq]
  exact AddCircle.hasSum_sq_fourierCoeff y

lemma domain (H : Singular ρ ε c α) (hd : 0 < δ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x : Fields,
      ((∃ y : Fields, (x,y) ∈ closure (testGraph δ ρ)) ↔ Summable (weight α x)) ∧
      ∀ y : Fields, (x,y) ∈ closure (testGraph δ ρ) →
        A * (∑' n, weight α x n) ≤ (∫ t, ‖y t‖^2 ∂haarAddCircle) ∧
        (∫ t, ‖y t‖^2 ∂haarAddCircle) ≤ B * (∑' n, weight α x n) := by
  obtain ⟨a,b,ha,hb,h⟩ := H.weighted_bounds hd
  refine ⟨a,b,ha,hb,?_⟩
  intro x
  have forward {y : Fields} (hy : (x,y) ∈ closure (testGraph δ ρ)) :
      Summable (weight α x) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => (le_inv_mul_iff₀ ha).mpr (h x n).1)
      ((energy_sum H.toProfile hd hy).summable.mul_left a⁻¹)
  constructor
  · refine ⟨fun ⟨_,hy⟩ => forward hy,fun hw => graph_of_summable H.toProfile hd x ?_⟩
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => (h x n).2)
      (hw.mul_left b)
  · intro y hy
    have hw := (forward hy).hasSum
    have he := energy_sum H.toProfile hd hy
    exact ⟨hasSum_le (fun n => (h x n).1) (hw.mul_left a) he,
      hasSum_le (fun n => (h x n).2) he (hw.mul_left b)⟩

#print axioms domain

def smoothGraph (δ : ℝ) (ρ : ℝ → ℝ) : Set (Fields × Fields) :=
  {p | ∃ u : Torus → ℂ, Continuous u ∧
    (∀ j : ℕ, ContDiff ℝ j (fun r : ℝ => u (r:Torus))) ∧
    (∫ t, u t ∂haarAddCircle) = 0 ∧
    (p.1 : Torus → ℂ) =ᵐ[haarAddCircle] u ∧
    (p.2 : Torus → ℂ) =ᵐ[haarAddCircle] gradient δ (scaled ρ δ) u}

lemma smooth_subset : smoothGraph δ ρ ⊆ testGraph δ ρ := by
  rintro p ⟨u,hu,hs,_,hx,hy⟩
  exact ⟨u,hu,hs 1,hx,hy⟩

lemma polynomial_zero (a : ℤ → ℂ) (s : Finset ℤ) (ha : a 0 = 0) :
    (∫ t, polynomial a s t ∂haarAddCircle) = 0 := by
  unfold polynomial
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro n _
    rw [integral_const_mul]
    by_cases hn : n = 0
    · rw [hn,ha,zero_mul]
    · have h := congrFun (AddCircle.fourierCoeff_fourier (T := (1:ℝ)) n) 0
      rw [Pi.single_eq_of_ne (Ne.symm hn)] at h
      have hz : (∫ t : Torus, AddCircle.fourier n t ∂haarAddCircle) = 0 := by
        simpa only [AddCircle.fourierCoeff,neg_zero,AddCircle.fourier_zero,one_smul] using h
      rw [hz,mul_zero]
  · intro n _
    exact (continuous_const.mul (AddCircle.fourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma smooth_closure (H : Profile ρ) (hd : 0 < δ) (x y : Fields)
    (hzero : (∫ t, x t ∂haarAddCircle) = 0) (h : (x,y) ∈ closure (testGraph δ ρ)) :
    (x,y) ∈ closure (smoothGraph δ ρ) := by
  let a := coefficients x
  let b := multiplied ρ δ a
  have ha : a 0 = 0 := by
    simpa only [a,coefficients,AddCircle.fourierCoeff,neg_zero,
      AddCircle.fourier_zero,one_smul] using hzero
  have hy : coefficients y = b := funext fun n => closure_coefficient H hd n h
  have hx : HasSum (terms a) x := sum_terms x
  have hg : HasSum (terms b) y := by rw [← hy]; exact sum_terms y
  refine mem_closure_of_tendsto (hx.prodMk hg) ?_
  apply Filter.Eventually.of_forall
  intro s
  refine ⟨polynomial a s,by unfold polynomial; fun_prop,polynomial_smooth a s,
    polynomial_zero a s ha,?_,?_⟩
  · simpa only [Prod.fst_sum] using partial_sum a s
  · rw [polynomial_gradient H hd]
    simpa only [Prod.snd_sum] using partial_sum b s

#print axioms smooth_closure

lemma gradient_unique (H : Profile ρ) (hd : 0 < δ) {x y z : Fields}
    (hy : (x,y) ∈ closure (testGraph δ ρ)) (hz : (x,z) ∈ closure (testGraph δ ρ)) :
    y = z := by
  have eq : coefficients y = coefficients z :=
    funext fun n => (closure_coefficient H hd n hy).trans (closure_coefficient H hd n hz).symm
  have he := sum_terms y
  rw [eq] at he
  exact he.unique (sum_terms z)

def l2Sq (x : Fields) := ∫ t, ‖x t‖^2 ∂haarAddCircle
def sobolevSq (α : ℝ) (x : Fields) := l2Sq x + ∑' n, weight α x n
def graphSq (x y : Fields) := l2Sq x + l2Sq y

lemma l2Sq_nonneg (x : Fields) : 0 ≤ l2Sq x :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma mean_zero {x y : Fields} (h : (x,y) ∈ closure (smoothGraph δ ρ)) :
    (∫ t, x t ∂haarAddCircle) = 0 := by
  have closed : IsClosed {p : Fields × Fields | coefficients p.1 0 = 0} :=
    isClosed_eq ((coefficient_continuous 0).comp continuous_fst) continuous_const
  have hz : coefficients x 0 = 0 := by
    refine closure_minimal ?_ closed h
    rintro p ⟨u,_,_,hu,hx,_⟩
    change coefficients p.1 0 = 0
    unfold coefficients
    rw [AddCircle.fourierCoeff_congr_ae hx]
    simpa only [AddCircle.fourierCoeff,neg_zero,AddCircle.fourier_zero,one_smul] using hu
  simpa only [coefficients,AddCircle.fourierCoeff,neg_zero,
    AddCircle.fourier_zero,one_smul] using hz

/-- Theorem 4. On the period-one torus the completion of smooth,
mean-zero graph pairs has precisely the mean-zero fractional Sobolev
domain. The limit gradient is unique. Its graph norm squared and the
Sobolev norm squared are equivalent with constants independent of x. -/
theorem sobolev (H : Singular ρ ε c α) (hd : 0 < δ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x : Fields,
      ((∃! y : Fields, (x,y) ∈ closure (smoothGraph δ ρ)) ↔
        (∫ t, x t ∂haarAddCircle) = 0 ∧ Summable (weight α x)) ∧
      ∀ y : Fields, (x,y) ∈ closure (smoothGraph δ ρ) →
        A * sobolevSq α x ≤ graphSq x y ∧ graphSq x y ≤ B * sobolevSq α x := by
  obtain ⟨a,b,ha,hb,h⟩ := domain H hd
  refine ⟨min 1 a,max 1 b,lt_min one_pos ha,hb.trans_le (le_max_right _ _),?_⟩
  intro x
  constructor
  · constructor
    · rintro ⟨y,hy,_⟩
      exact ⟨mean_zero hy,(h x).1.mp ⟨y,closure_mono smooth_subset hy⟩⟩
    · rintro ⟨hzero,hw⟩
      obtain ⟨y,hy⟩ := (h x).1.mpr hw
      exact ⟨y, smooth_closure H.toProfile hd x y hzero hy,fun _ hz =>
        gradient_unique H.toProfile hd (closure_mono smooth_subset hz) hy⟩
  · intro y hy
    obtain ⟨hl,hr⟩ := (h x).2 y (closure_mono smooth_subset hy)
    have hw : 0 ≤ ∑' n, weight α x n := tsum_nonneg (fun _ => sq_nonneg _)
    unfold sobolevSq graphSq
    rw [mul_add,mul_add]
    exact ⟨add_le_add (mul_le_of_le_one_left (l2Sq_nonneg x) (min_le_left _ _))
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hw).trans hl),
      add_le_add (le_mul_of_one_le_left (l2Sq_nonneg x) (le_max_left _ _))
        (hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw))⟩

#print axioms sobolev

end NonLocalLib.Application.P6.Scaling
