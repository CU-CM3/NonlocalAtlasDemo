module

public import NonLocalLib.Kernel.HalfCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Open-interval comparison for finite interaction mass

An approximate supremum suffices. The pointwise equation is needed
only in (0,1), with no equation at the Neumann endpoint and no
continuity through the interface with the constrained collar.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.HalfRow
open MeasureTheory Set Filter
open scoped NNReal

variable {δ A x s ε : ℝ} {u v f : ℝ → ℝ} {k : ℝ → ℝ≥0} {ν : Measure ℝ}

theorem Radial.finite_increments (p : Radial k δ)
    (mass : IntegrableOn (fun s => (k s : ℝ)) (Ioi 0)) : IsFiniteMeasure (increments k) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  unfold increments
  rw [integrable_withDensity_iff_integrable_smul p.density]
  simpa [NNReal.smul_def,smul_eq_mul] using mass.const_mul (2:ℝ)

theorem Radial.avoid (p : Radial k δ) (x : ℝ) : ∀ᵐ s ∂increments k, s ≠ x := by
  unfold increments
  apply (ae_withDensity_iff p.density.coe_nnreal_ennreal).mpr
  apply ae_restrict_of_ae
  have h : ∀ᵐ s : ℝ, s ≠ x := by
    rw [ae_iff]
    simp
  exact h.mono fun _ hs _ => hs

theorem jump_near {w : ℝ → ℝ} (hx : x ∈ Ioo 0 1) (hs : s ∈ Icc 0 δ)
    (avoid : s ≠ x) (he : 0 < ε)
    (near : ∀ y ∈ Ioc 0 (1+δ), w y ≤ w x + ε) :
    -(2*ε) ≤ jump w x s := by
  have x₁ := hx.1
  have x₂ := hx.2
  have s₁ := hs.1
  have s₂ := hs.2
  have r := near (x+s) ⟨by linarith,by linarith⟩
  unfold jump
  split
  · rename_i h
    have l := near (x-s) ⟨sub_pos.mpr (lt_of_le_of_ne h avoid),by linarith⟩
    linarith
  · linarith

variable [IsFiniteMeasure ν]

theorem exclude_near (p : Horizon ν δ) (avoid : ∀ y, ∀ᵐ s ∂ν, s ≠ y)
    (hA : 0 ≤ A) (r : Regular δ A u f) (eq : Solves ν v f (Ioo 0 1))
    {σ : ℝ} (sign : |σ| = 1) (hx : x ∈ Ioo 0 1)
    (he : 0 < ε) (hs : ν.real univ * (2*ε) < δ^2)
    (near : ∀ y ∈ Ioc 0 (1+δ), perturbed u v ((6*A+1)*δ^2) σ y ≤
      perturbed u v ((6*A+1)*δ^2) σ x + ε) : False := by
  obtain ⟨hi,hz⟩ := eq.center p hx
  have cmp : (∫ s, δ^2 * s^2 - 2*ε ∂ν) ≤ (∫ s, σ * defect v f x s ∂ν) := by
    apply integral_mono_ae ((p.finite.const_mul _).sub (integrable_const _)) (hi.const_mul _)
    filter_upwards [p.range,avoid x] with s hr ha
    have jm := jump_near hx hr ha he near
    rw [jump_perturbed _ _ f] at jm
    have low : -(6*A*δ^2 * cost x s) ≤ σ * defect u f x s := by
      apply (abs_le.mp ?_).1
      rw [abs_mul,sign,one_mul]
      exact relative hA r ⟨hx.1.le,hx.2⟩ hr
    change δ^2*s^2-2*ε ≤ σ * defect v f x s
    linarith only [jm,low,mul_le_mul_of_nonneg_left (cost_ge hx.1.le hr.1) (sq_nonneg δ)]
  rw [integral_sub (p.finite.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,smul_eq_mul,integral_const_mul,p.unit,hz,mul_one,mul_zero] at cmp
  exact hs.not_ge (sub_nonpos.mp cmp)

/-- For finite mass the error can jump at the right collar. Boundedness
in the open interval replaces every continuity and attainment assumption. -/
theorem open_error (p : Horizon ν δ) (avoid : ∀ y, ∀ᵐ s ∂ν, s ≠ y)
    (pos : 0 < δ) (small : δ ≤ 1) (hA : 0 ≤ A)
    (r : Regular δ A u f) (eq : Solves ν v f (Ioo 0 1))
    (bounded : ∃ B : ℝ, ∀ y ∈ Ioo 0 1, |v y - u y| ≤ B)
    (collar : ∀ y ∈ Icc 1 (1+δ), v y = u y) :
    ∀ x ∈ Ioo 0 1, |v x-u x| ≤ (8*(6*A+1))*δ^2 := by
  let K := (6*A+1)*δ^2
  have hk : 0 ≤ K := by unfold K; positivity
  have bar (y : ℝ) (hy : y ∈ Ioc 0 (1+δ)) : barrier y ≤ 8 := by
    unfold barrier
    have y2 := hy.2.trans (by linarith : 1+δ ≤ 2)
    nlinarith [hy.1]
  obtain ⟨B,hB⟩ := bounded
  have bound (σ : ℝ) (sign : |σ| = 1) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      σ*(v x-u x) ≤ 8*K := by
    let w := perturbed u v K σ
    let S := w '' (Ioc 0 (1+δ))
    have outside (y : ℝ) (hy : y ∈ Ioc 0 (1+δ)) (h : 1 ≤ y) : w y ≤ 8*K := by
      simp only [w,perturbed,collar y ⟨h,hy.2⟩,sub_self,mul_zero,zero_add]
      exact (mul_le_mul_of_nonneg_left (bar y hy) hk).trans_eq (mul_comm _ _)
    have bb : BddAbove S := by
      refine ⟨max B 0 + 8*K, ?_⟩
      rintro _ ⟨y,hy,rfl⟩
      rcases lt_or_ge y 1 with h|h
      · have b : σ*(v y-u y) ≤ max B 0 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul,sign,one_mul]
          exact (hB y ⟨hy.1,h⟩).trans (le_max_left _ _)
        exact add_le_add b ((mul_le_mul_of_nonneg_left (bar y hy) hk).trans_eq (mul_comm _ _))
      · exact (outside y hy h).trans (le_add_of_nonneg_left (le_max_right _ _))
    have mem : w x ∈ S := ⟨x,⟨hx.1,by linarith [hx.2]⟩,rfl⟩
    by_contra! hfail
    have above : 8*K < sSup S := by
      refine hfail.trans_le (le_trans ?_ (le_csSup bb mem))
      exact le_add_of_nonneg_right (mul_nonneg hk (by unfold barrier; have := hx.1; positivity))
    let M := ν.real univ
    have hm : 0 ≤ M := measureReal_nonneg
    let ε := min ((sSup S-8*K)/2) (δ^2/(2*(M+1)))
    have he : 0 < ε := lt_min (half_pos (sub_pos.mpr above)) (by positivity)
    have hsmall : M*(2*ε) < δ^2 := by
      have h := (le_div_iff₀ (show 0 < 2*(M+1) by positivity)).mp
        (show ε ≤ δ^2/(2*(M+1)) from min_le_right _ _)
      linarith
    obtain ⟨_,⟨z,hz,rfl⟩,htop⟩ := exists_lt_of_lt_csSup ⟨w x,mem⟩
      (show sSup S - ε < sSup S by linarith)
    have zin : z < 1 := by
      by_contra! bad
      have l : ε ≤ (sSup S-8*K)/2 := min_le_left _ _
      linarith only [outside z hz bad,l,htop,above]
    refine exclude_near p avoid hA r eq sign ⟨hz.1,zin⟩ he hsmall ?_
    intro y hy
    have h := le_csSup bb (show w y ∈ S from ⟨y,hy,rfl⟩)
    change w y ≤ w z + ε
    linarith
  intro x hx
  rw [abs_le]
  have plus := bound 1 (by norm_num) x hx
  have minus := bound (-1) (by norm_num) x hx
  unfold K at plus minus
  constructor <;> linarith

end NonLocalLib.Kernel.HalfRow
