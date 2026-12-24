module

public import NonLocalLib.Application.N9ProjectionTorus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Convergence of the three-dimensional spectral Stokes solver

Du and Tian, arXiv:1805.08261v2 (3 July 2019), (2.2)–(2.3), (2.8)–(2.10),
(3.7)–(3.9), (3.13)–(3.14), Theorem 15 (5.1) on p. 16.
https://arxiv.org/pdf/1805.08261v2

We work in the paper's Fourier formulation. The constitutive data are
the radial profiles in spherical coordinates, not symbol bounds. The
physical-space to polar-symbol calculation of Lemmas 2 and 3 is separate.
No claim is made here about (5.2) or (5.3).
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.FixedHorizon
open MeasureTheory Set Real Filter Topology

variable {δ β ν : ℝ}

local instance normalizedHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {q g : ℝ → ℝ} {f u : VectorSignal} {p : Signal}

/-- The two normalized unit-ball profiles in polar coordinates.
The radial factors of (2.8) and (2.9) are 2π and 4π in dimension three.
The constant and small radius in (3.13) may depend on the profile. -/
structure Profiles (ω w : ℝ → ℝ) (β : ℝ) : Prop where
  diffusion_nonneg : ∀ r ∈ Ioo 0 1, 0 ≤ ω r
  gradient_nonneg : ∀ r ∈ Ioo 0 1, 0 ≤ w r
  diffusion_mass : 2 * π * (∫ r in Ioo 0 1, r ^ 4 * ω r) = 3
  gradient_mass : 4 * π * (∫ r in Ioo 0 1, r ^ 3 * w r) = 3
  exponent : β ∈ Ioo (-1) 1
  monotone : AntitoneOn (fun r => r ^ 2 * w r) (Ioo 0 1)
  fractional : ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ r ∈ Ioo 0 ε, w r = c / r ^ (3 + β)

/-- The two area-weighted radial kernels in (3.7) and (3.9) after (2.10).
Values on the sphere and at zero are set to zero. -/
def scaledDiffusion (δ : ℝ) (ω : ℝ → ℝ) (r : ℝ) :=
  if r ∈ Ioo 0 δ then r ^ 2 * ω (r/δ) / δ^5 else 0

def scaledGradient (δ : ℝ) (w : ℝ → ℝ) (r : ℝ) :=
  if r ∈ Ioo 0 δ then r ^ 2 * w (r/δ) / δ^4 else 0

lemma scale_mem (hδ : 0 < δ) (r : ℝ) : r/δ ∈ Ioo (0 : ℝ) 1 ↔ r ∈ Ioo 0 δ := by
  simp only [mem_Ioo, div_pos_iff_of_pos_right hδ, div_lt_iff₀ hδ, one_mul]

lemma rescaled_integral (hδ : 0 < δ) (F : ℝ → ℝ) :
    (∫ r, δ⁻¹ * (Ioo (0 : ℝ) 1).indicator F (r/δ)) = ∫ r in Ioo 0 1, F r := by
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hδ, smul_eq_mul,
    inv_mul_cancel_left₀ hδ.ne', integral_indicator measurableSet_Ioo]

variable {ω w : ℝ → ℝ}

lemma Profiles.diffusion (H : Profiles ω w β) (hδ : 0 < δ) :
    Diffusion (scaledDiffusion δ ω) δ := by
  refine ⟨hδ, ?_, ?_, ?_⟩
  · intro r
    unfold scaledDiffusion
    split
    · rename_i hr
      exact div_nonneg (mul_nonneg (sq_nonneg _) (H.diffusion_nonneg _ ((scale_mem hδ r).mpr hr)))
        (by positivity)
    · exact le_rfl
  · intro r hr
    exact ite_eq_right (fun h => hr ⟨h.1,h.2.le⟩)
  · have hm : 0 < ∫ r in Ioo (0 : ℝ) 1, r ^ 4 * ω r := by
      by_contra! hn
      have hs := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*π) hn
      linarith [H.diffusion_mass]
    refine hm.trans_eq ?_
    rw [← rescaled_integral hδ (fun r => r ^ 4 * ω r)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun r => ?_
    simp only [scaledDiffusion, Set.indicator, scale_mem hδ]
    split
    · field_simp
    · ring

lemma Profiles.gradient (H : Profiles ω w β) (hδ : 0 < δ) :
    Gradient (scaledGradient δ w) β := by
  refine ⟨H.exponent.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    unfold scaledGradient
    split
    · rename_i hr
      exact div_nonneg (mul_nonneg (sq_nonneg _) (H.gradient_nonneg _ ((scale_mem hδ r).mpr hr)))
        (by positivity)
    · exact le_rfl
  · intro r hr
    exact ite_eq_right (fun h => hr.not_gt h.1)
  · intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    by_cases hry : y < δ
    · have hx' : x ∈ Ioo 0 δ := ⟨hx, hxy.trans_lt hry⟩
      have hy' : y ∈ Ioo 0 δ := ⟨hy,hry⟩
      have hm := H.monotone ((scale_mem hδ _).mpr hx') ((scale_mem hδ _).mpr hy')
        (div_le_div_of_nonneg_right hxy hδ.le)
      dsimp at hm
      rw [div_pow, div_pow] at hm
      rw [scaledGradient, scaledGradient, ite_eq_left hx', ite_eq_left hy']
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hm
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < δ^2)).mp hm
    · have hy' : y ∉ Ioo 0 δ := fun h => hry h.2
      rw [scaledGradient, ite_eq_right hy', scaledGradient]
      split
      · rename_i hr
        exact div_nonneg (mul_nonneg (sq_nonneg _)
          (H.gradient_nonneg _ ((scale_mem hδ x).mpr hr))) (by positivity)
      exact le_rfl
  · have he : (∫ r, r * scaledGradient δ w r) = ∫ r in Ioo (0 : ℝ) 1, r ^ 3 * w r := by
      rw [← rescaled_integral hδ (fun r => r ^ 3 * w r)]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun r => ?_
      simp only [scaledGradient, Set.indicator, scale_mem hδ]
      split
      · field_simp
      · ring
    by_contra hn
    rw [integral_undef hn] at he
    have h := H.gradient_mass
    rw [← he, mul_zero] at h
    norm_num at h
  · obtain ⟨ε,c,hε,hc,hpow⟩ := H.fractional
    refine ⟨min δ (δ * ε), c * δ ^ (3 + β) / δ^4, by positivity, by positivity, ?_⟩
    intro r hr
    have h₀ := hr.1
    have hrδ : r ∈ Ioo 0 δ := ⟨h₀, hr.2.trans_le (min_le_left _ _)⟩
    have hrε : r/δ ∈ Ioo (0 : ℝ) ε :=
      ⟨div_pos h₀ hδ, (div_lt_iff₀ hδ).mpr (by rw [mul_comm]; exact hr.2.trans_le (min_le_right _ _))⟩
    have hp : r ^ (-1 - β) = r ^ (2 : ℕ) / r ^ (3 + β) := by
      rw [show -1 - β = (2 : ℝ) - (3 + β) by ring, Real.rpow_sub h₀]
      norm_num
    rw [scaledGradient, ite_eq_left hrδ, hpow _ hrε, Real.div_rpow h₀.le hδ.le, hp]
    field_simp

/-- The normalized periodic Fourier system at every nonzero wavevector,
using the actual integral symbols of (3.7)–(3.9). -/
def Solves (ν : ℝ) (q g : ℝ → ℝ) (f u : VectorSignal) (p : Signal) : Prop :=
  vectorCoeff f 0 = 0 ∧ vectorCoeff u 0 = 0 ∧ coeff p 0 = 0 ∧
    ∀ k ≠ (0 : Freq), Block ν (diffusionSymbol q (radius k)) (gradientSymbol g (radius k))
      k (vectorCoeff f k) (vectorCoeff u k) (coeff p k)

/-- Compute each mode directly from the force. -/
def velocityMode (ν : ℝ) (q : ℝ → ℝ) (f : VectorSignal) (k : Freq) : Triple :=
  if k = 0 then 0 else speed ν (diffusionSymbol q (radius k)) k (vectorCoeff f k)

def pressureMode (g : ℝ → ℝ) (f : VectorSignal) (k : Freq) : ℂ :=
  if k = 0 then 0 else pressure (gradientSymbol g (radius k)) k (vectorCoeff f k)

lemma speed_square (hν : 0 < ν) (hq : Diffusion q δ) (f : VectorSignal) (j : Fin 3) :
    Summable fun k => ‖velocityMode ν q f k j‖ ^ 2 := by
  obtain ⟨L,hL,hl⟩ := diffusion_lower hq
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((vector_square f).mul_left ((2 / (ν * L)) ^ 2))
  intro k
  rw [← mul_pow, velocityMode]
  split
  · simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rename_i hk
    exact pow_le_pow_left₀ (norm_nonneg _) (speed_bound hk hν hL (hl _ (radius_lower hk)) _ j) 2

lemma pressure_square (hg : Gradient g β) (hf : SobolevLoad β f) :
    Summable fun k => ‖pressureMode g f k‖ ^ 2 := by
  obtain ⟨B,hB,hb⟩ := gradient_lower hg
  unfold SobolevLoad at hf
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hf.mul_left (B⁻¹ ^ 2))
  intro k
  rw [← mul_pow, pressureMode]
  split
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rename_i hk
    exact pow_le_pow_left₀ (norm_nonneg _) (pressure_bound hk hB (hb _ (radius_lower hk)) _) 2

lemma symbols_positive (hq : Diffusion q δ) (hg : Gradient g β) {k : Freq} (hk : k ≠ 0) :
    0 < diffusionSymbol q (radius k) ∧ 0 < gradientSymbol g (radius k) := by
  obtain ⟨L,hL,hl⟩ := diffusion_lower hq
  obtain ⟨B,hB,hb⟩ := gradient_lower hg
  have h₁ := radius_lower hk
  have hr := zero_lt_one.trans_le h₁
  exact ⟨hL.trans_le (hl _ h₁), (by positivity : 0 < B * radius k ^ β).trans_le (hb _ h₁)⟩

theorem solution_exists (hν : 0 < ν) (hq : Diffusion q δ) (hg : Gradient g β)
    (hmean : vectorCoeff f 0 = 0) (hf : SobolevLoad β f) :
    ∃ (u : VectorSignal) (p : Signal), Solves ν q g f u p := by
  choose u hu using fun j => signal_exists (fun k => velocityMode ν q f k j)
    (speed_square hν hq f j)
  obtain ⟨p,hp⟩ := signal_exists _ (pressure_square hg hf)
  have hv (k : Freq) : vectorCoeff u k = velocityMode ν q f k := by
    funext j
    exact hu j k
  refine ⟨u,p,hmean,?_,?_,?_⟩
  · rw [hv, velocityMode, ite_eq_left rfl]
  · rw [hp, pressureMode, ite_eq_left rfl]
  · intro k hk
    obtain ⟨hl,hb⟩ := symbols_positive hq hg hk
    rw [hv, hp, velocityMode, pressureMode, ite_eq_right hk, ite_eq_right hk]
    exact block_solution hk hν hl hb _

lemma solution_coeff (hν : 0 < ν) (hq : Diffusion q δ) (hg : Gradient g β)
    (hu : Solves ν q g f u p) (k : Freq) :
    vectorCoeff u k = velocityMode ν q f k ∧ coeff p k = pressureMode g f k := by
  by_cases hk : k = 0
  · subst k
    simp [velocityMode, pressureMode, hu.2.1, hu.2.2.1]
  obtain ⟨hl,hb⟩ := symbols_positive hq hg hk
  rw [velocityMode, pressureMode, ite_eq_right hk, ite_eq_right hk]
  exact block_unique hk hν hl hb (hu.2.2.2 k hk) (block_solution hk hν hl hb _)

theorem solution_unique (hν : 0 < ν) (hq : Diffusion q δ) (hg : Gradient g β)
    (hu : Solves ν q g f u p) {v : VectorSignal} {r : Signal} (hv : Solves ν q g f v r) :
    u = v ∧ p = r := by
  have h₁ := solution_coeff hν hq hg hu
  have h₂ := solution_coeff hν hq hg hv
  refine ⟨?_, coeff_ext (fun k => (h₁ k).2.trans (h₂ k).2.symm)⟩
  funext j
  exact coeff_ext (fun k => congrFun ((h₁ k).1.trans (h₂ k).1.symm) j)

def projected (N : ℕ) (f : VectorSignal) : VectorSignal := fun j => project N (f j)

def velocityN (ν : ℝ) (q : ℝ → ℝ) (f : VectorSignal) (N : ℕ) : VectorSignal :=
  fun j => polynomial N (fun k => velocityMode ν q f k j)

def pressureN (g : ℝ → ℝ) (f : VectorSignal) (N : ℕ) : Signal :=
  polynomial N (pressureMode g f)

lemma projected_coeff (N : ℕ) (f : VectorSignal) (k : Freq) :
    vectorCoeff (projected N f) k = if radius k ≤ N then vectorCoeff f k else 0 := by
  funext j
  simp only [vectorCoeff, projected, project_coeff]
  split <;> rfl

lemma projection_solves (hu : Solves ν q g f u p) (N : ℕ) :
    Solves ν q g (projected N f) (projected N u) (project N p) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [projected_coeff, hu.1, ite_self]
  · rw [projected_coeff, hu.2.1, ite_self]
  · rw [project_coeff, hu.2.2.1, ite_self]
  · intro k hk
    rw [projected_coeff, projected_coeff, project_coeff]
    split
    · exact hu.2.2.2 k hk
    · simp [Block, dot]

lemma spectral_eq_projection (hν : 0 < ν) (hq : Diffusion q δ) (hg : Gradient g β)
    (hu : Solves ν q g f u p) (N : ℕ) :
    velocityN ν q f N = projected N u ∧ pressureN g f N = project N p := by
  have he := solution_coeff hν hq hg hu
  constructor
  · funext j
    apply coeff_ext
    intro k
    rw [velocityN, projected, polynomial_coeff, project_coeff]
    exact congrArg (fun a : Triple => if radius k ≤ N then a j else 0) (he k).1.symm
  · apply coeff_ext
    intro k
    rw [pressureN, polynomial_coeff, project_coeff, (he k).2]

theorem convergence (hν : 0 < ν) (hq : Diffusion q δ) (hg : Gradient g β)
    (hu : Solves ν q g f u p) :
    Tendsto (fun N => vectorNorm (velocityN ν q f N - u)) atTop (𝓝 0) ∧
    Tendsto (fun N => ‖pressureN g f N - p‖) atTop (𝓝 0) := by
  have he := spectral_eq_projection hν hq hg hu
  simp only [fun N => (he N).1, fun N => (he N).2]
  exact ⟨vector_project_tendsto u, project_tendsto p⟩

-- claim: N9-result-5@1
/-- Theorem 15 (5.1) in the paper's three-dimensional Fourier formulation.
From the normalized radial profiles, positive viscosity, fixed positive
horizon and mean-zero L² ∩ H^{-β} data, construct the unique mean-zero
L² solution of the integral-symbol system. The finite Euclidean cutoffs
are computed directly from the load, solve the projected equations and
converge in both physical L² norms. No symbol estimates or existence of
a square-integrable solution are assumed. -/
theorem fixedHorizon (hδ : 0 < δ) (hν : 0 < ν) (H : Profiles ω w β)
    (f : VectorSignal) (hmean : ∀ j, (∫ x, f j x) = 0) (hf : SobolevLoad β f) :
    let q := scaledDiffusion δ ω
    let g := scaledGradient δ w
    ∃ (u : VectorSignal) (p : Signal), Solves ν q g f u p ∧
      (∀ v r, Solves ν q g f v r → u = v ∧ p = r) ∧
      (∀ N, Solves ν q g (projected N f) (velocityN ν q f N) (pressureN g f N) ∧
        velocityN ν q f N = projected N u ∧ pressureN g f N = project N p) ∧
      Tendsto (fun N => vectorNorm (velocityN ν q f N - u)) atTop (𝓝 0) ∧
      Tendsto (fun N => ‖pressureN g f N - p‖) atTop (𝓝 0) := by
  have hq := H.diffusion hδ
  have hg := H.gradient hδ
  have h₀ : vectorCoeff f 0 = 0 := by
    funext j
    exact (coeff_mean (f j)).trans (hmean j)
  obtain ⟨u,p,hu⟩ := solution_exists hν hq hg h₀ hf
  refine ⟨u,p,hu,fun _ _ => solution_unique hν hq hg hu, ?_, convergence hν hq hg hu⟩
  intro N
  have he := spectral_eq_projection hν hq hg hu N
  refine ⟨?_,he⟩
  rw [he.1,he.2]
  exact projection_solves hu N

#print axioms Profiles.diffusion
#print axioms Profiles.gradient
#print axioms solution_exists
#print axioms solution_unique
#print axioms spectral_eq_projection
#print axioms fixedHorizon

end NonLocalLib.Application.N9.FixedHorizon
