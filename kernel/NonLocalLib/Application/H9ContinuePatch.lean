module

public import NonLocalLib.Application.H9ContinueSector
public import NonLocalLib.Application.H9ContinueSlit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Control of both deformed half-contours

The small angular enlargement is quantified by
exp(−2 τ R cos θ) ≤ 17/16. The explicit sign certificate for all
six BDF symbols applies on this entire neighborhood.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {τ δ R θ s : ℝ} {k : ℕ} {z : ℂ}

theorem Sector.cos_nonpositive (g : Sector τ δ R θ) : Real.cos θ ≤ 0 :=
  Real.cos_nonpos_of_pi_div_two_le_of_le g.angle.le
    (g.limit.le.trans (le_add_of_nonneg_right (by positivity)))

theorem Sector.re_bound (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1) :
    patch δ R (s*θ) ⊆ {z : ℂ | R * Real.cos θ ≤ z.re} := by
  have hθ : 0 < θ := lt_trans (by positivity) g.angle
  have hR := g.radius.trans_le g.ray
  have hc : Real.cos (s*θ) = Real.cos θ := by rcases hs with rfl|rfl <;> simp
  have hz : R * Real.cos θ ≤ δ :=
    (mul_nonpos_of_nonneg_of_nonpos hR.le g.cos_nonpositive).trans g.radius.le
  have hp (r φ : ℝ) (hr : δ ≤ r) (hr' : r ≤ R) (hφ : Real.cos θ ≤ Real.cos φ) :
      R * Real.cos θ ≤ (point r φ).re := by
    rw [point_coordinates]
    simp only [line,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    exact (mul_le_mul_of_nonpos_right hr' g.cos_nonpositive).trans
      (mul_le_mul_of_nonneg_left hφ (g.radius.le.trans hr))
  refine convexHull_min ?_ (convex_halfSpace_ge (Complex.reLm.isLinear) _)
  rintro _ ((⟨φ,hφ,rfl⟩|⟨r,hr,rfl⟩)|(⟨_,_,rfl⟩|⟨x,hx,rfl⟩))
  · apply hp _ _ le_rfl g.ray
    rcases hs with rfl|rfl
    · rw [one_mul,Set.uIcc_of_le hθ.le] at hφ
      exact Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 g.limit.le hφ.2
    · rw [neg_one_mul,Set.uIcc_of_ge (neg_nonpos.mpr hθ.le)] at hφ
      rw [← Real.cos_neg φ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr hφ.2) g.limit.le (neg_le.mp hφ.1)
  · rw [Set.uIcc_of_le g.ray] at hr
    exact hp r _ hr.1 hr.2 hc.ge
  · simpa [line] using hz
  · rw [hc,Set.uIcc_of_ge hz] at hx
    simpa only [Set.mem_ofPred_eq,line,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
      using hx.1

theorem Sector.real_image (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1)
    (hz : z ∈ patch δ R (s*θ)) (hi : (diskPoint τ z).im = 0) :
    (diskPoint τ z).re < 1 := by
  obtain ⟨ha,hb,hc⟩ := g.side_patch hs hz
  have hp := mul_nonneg g.step.le ha
  have hl := (mul_le_mul_of_nonneg_left hb g.step.le).trans_eq g.cutoff
  have hre : (diskPoint τ z).re =
      Real.exp (-(τ*z.re)) * Real.cos (τ*(s*z.im)) := by
    rw [diskPoint,exp_re]
    rcases hs with rfl|rfl <;> simp
  have him : Real.sin (τ * (s*z.im)) = 0 := by
    rw [diskPoint,exp_im] at hi
    have hh := (mul_eq_zero.mp hi).resolve_left (Real.exp_ne_zero _)
    rcases hs with rfl|rfl <;> simpa using hh
  rw [hre]
  rcases hp.eq_or_lt with he|he
  · have hpos := hc ((mul_eq_zero.mp he.symm).resolve_left g.step.ne')
    rw [← he,Real.cos_zero,mul_one,Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos g.step hpos)
  rcases hl.eq_or_lt with hπ|hπ
  · rw [hπ,Real.cos_pi,mul_neg,mul_one]
    exact (neg_lt_zero.mpr (Real.exp_pos _)).trans zero_lt_one
  · exact ((Real.sin_pos_of_pos_of_lt_pi he hπ).ne' him).elim

theorem Sector.symbol_on_patch (g : Sector τ δ R θ)
    (hangle : Real.exp (-(2*τ*R*Real.cos θ)) ≤ 17/16) (hk : 1 ≤ k) (hk' : k ≤ 6)
    (hs : s = 1 ∨ s = -1) (hz : z ∈ patch δ R (s*θ)) :
    symbol k τ (diskPoint τ z) ∈ slitPlane := by
  refine symbol_slit hk hk' g.step ?_ (g.real_image hs hz)
  have hbound : R * Real.cos θ ≤ z.re := g.re_bound hs hz
  rw [diskPoint,norm_exp,neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    sq,← Real.exp_add]
  refine (Real.exp_le_exp.mpr ?_).trans hangle
  linarith only [mul_le_mul_of_nonneg_left hbound g.step.le]

theorem Sector.symbol_slit (g : Sector τ δ R θ)
    (hangle : Real.exp (-(2*τ*R*Real.cos θ)) ≤ 17/16) (hk : 1 ≤ k) (hk' : k ≤ 6)
    (z : ℂ) (hz : z ∈ sheet τ δ R θ) : symbol k τ z ∈ slitPlane := by
  rcases hz with hz|⟨w,hw,rfl⟩
  · exact symbol_disc hk hk' g.step z hz
  rcases hw with hw|hw
  · exact g.symbol_on_patch (s := 1) hangle hk hk' (.inl rfl) (by simpa using hw)
  · exact g.symbol_on_patch (s := -1) hangle hk hk' (.inr rfl) (by simpa using hw)

#print axioms Sector.symbol_slit

end NonLocalLib.Application.H9Continue
