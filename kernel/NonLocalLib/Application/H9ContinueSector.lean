module

public import NonLocalLib.Application.H9ContinueInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The finite contour and its two analytic patches

We verify directly that exp(−τ z) never equals one on either half
of the region used for contour deformation, including the endpoints.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {δ R θ τ s B : ℝ}

structure Sector (τ δ R θ : ℝ) : Prop where
  step : 0 < τ
  radius : 0 < δ
  angle : Real.pi/2 < θ
  limit : θ < Real.pi
  ray : δ ≤ R
  arc : δ ≤ R * Real.sin θ
  cutoff : τ * (R * Real.sin θ) = Real.pi

def sheet (τ δ R θ : ℝ) : Set ℂ :=
  disc ∪ diskPoint τ '' (patch δ R θ ∪ patch δ R (-θ))

def side (s B : ℝ) : Set ℂ :=
  {z | 0 ≤ s*z.im ∧ s*z.im ≤ B ∧ (s*z.im = 0 → 0 < z.re)}

theorem side_convex (s B : ℝ) : Convex ℝ (side s B) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h₁,h₂,h₃⟩ := hx
  obtain ⟨k₁,k₂,k₃⟩ := hy
  have hax := mul_nonneg ha h₁
  have hby := mul_nonneg hb k₁
  simp only [side,Set.mem_ofPred_eq,add_im,smul_im,smul_eq_mul,add_re,smul_re]
  constructor
  · linarith only [hax,hby]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left k₂ hb,
      congrArg (fun t => t*B) hab]
  intro he
  rcases ha.eq_or_lt with ha|ha
  · have hb : b = 1 := by linarith only [ha,hab]
    rw [← ha,hb,zero_mul,zero_add,one_mul] at he ⊢
    exact k₃ he
  have hz : s*x.im = 0 := (mul_eq_zero.mp (by linarith only [he,hax,hby] :
    a*(s*x.im) = 0)).resolve_left ha.ne'
  have hp := mul_pos ha (h₃ hz)
  rcases hb.eq_or_lt with hb|hb
  · rw [← hb,zero_mul,add_zero]
    exact hp
  have hz' : s*y.im = 0 := (mul_eq_zero.mp (by linarith only [he,hax,hby] :
    b*(s*y.im) = 0)).resolve_left hb.ne'
  exact add_pos hp (mul_pos hb (k₃ hz'))

theorem point_side (ha : 0 < δ) (hp : 0 ≤ θ) (hl : θ < Real.pi)
    (hb : δ * Real.sin θ ≤ B) (hs : s = 1 ∨ s = -1) : point δ (s*θ) ∈ side s B := by
  have he : s * (δ * Real.sin (s*θ)) = δ * Real.sin θ := by
    rcases hs with rfl|rfl <;> simp
  rw [point_coordinates]
  simp only [side,Set.mem_ofPred_eq,line,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,he,
    add_re,mul_I_re,neg_zero,add_zero]
  refine ⟨mul_nonneg ha.le (Real.sin_nonneg_of_nonneg_of_le_pi hp hl.le),hb,fun h => ?_⟩
  rcases hp.eq_or_lt with hz|hz
  · rw [← hz,mul_zero,Real.cos_zero,mul_one]
    exact ha
  · exact ((mul_pos ha (Real.sin_pos_of_pos_of_lt_pi hz hl)).ne' h).elim

theorem Sector.side_patch (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1) :
    patch δ R (s*θ) ⊆ side s (R * Real.sin θ) := by
  have hθ : 0 < θ := lt_trans (by positivity) g.angle
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ g.limit
  have hR := g.radius.trans_le g.ray
  have hp := mul_pos hR hsin
  have he : R * Real.sin (s*θ) = s * (R * Real.sin θ) := by
    rcases hs with rfl|rfl <;> simp
  apply convexHull_min _ (side_convex _ _)
  rintro _ ((⟨φ,hφ,rfl⟩|⟨r,hr,rfl⟩)|(⟨y,hy,rfl⟩|⟨x,_,rfl⟩))
  · have ht : 0 ≤ s*φ ∧ s*φ ≤ θ := by
      rcases hs with rfl|rfl
      · simpa only [one_mul,Set.uIcc_of_le hθ.le,Set.mem_Icc] using hφ
      · rw [neg_one_mul,Set.uIcc_of_ge (neg_nonpos.mpr hθ.le)] at hφ
        rw [neg_one_mul]
        exact ⟨neg_nonneg.mpr hφ.2,neg_le.mp hφ.1⟩
    have hφ' : φ = s*(s*φ) := by rcases hs with rfl|rfl <;> simp
    rw [hφ']
    exact point_side g.radius ht.1 (ht.2.trans_lt g.limit)
      ((mul_le_of_le_one_right g.radius.le (Real.sin_le_one _)).trans g.arc) hs
  · rw [Set.uIcc_of_le g.ray] at hr
    exact point_side (g.radius.trans_le hr.1) hθ.le g.limit
      (mul_le_mul_of_nonneg_right hr.2 hsin.le) hs
  · rw [he] at hy
    have hy' : 0 ≤ s*y ∧ s*y ≤ R * Real.sin θ := by
      rcases hs with rfl|rfl
      · simpa only [one_mul,Set.uIcc_of_le hp.le,Set.mem_Icc] using hy
      · rw [neg_one_mul,Set.uIcc_of_ge (neg_nonpos.mpr hp.le)] at hy
        rw [neg_one_mul]
        exact ⟨neg_nonneg.mpr hy.2,neg_le.mp hy.1⟩
    simpa [side,line] using And.intro hy'.1 (And.intro hy'.2
      (show s*y = 0 → 0 < δ from fun _ => g.radius))
  · have hx : s * (R * Real.sin (s*θ)) = R * Real.sin θ := by
      rw [he]
      rcases hs with rfl|rfl <;> simp
    simp only [side,Set.mem_ofPred_eq,line,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,hx]
    exact ⟨hp.le,le_rfl,fun hh => (hp.ne' hh).elim⟩

theorem Sector.patch_ne_one (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1)
    {z : ℂ} (hz : z ∈ patch δ R (s*θ)) : diskPoint τ z ≠ 1 := by
  intro he
  obtain ⟨ha,hb,hc⟩ := g.side_patch hs hz
  have hq : exp (((s:ℂ)*τ)*z) = 1 := by
    unfold diskPoint at he
    rcases hs with rfl|rfl
    · rw [ofReal_one,one_mul]
      rw [neg_mul,exp_neg,inv_eq_one] at he
      exact he
    · simp only [ofReal_neg,ofReal_one,neg_one_mul]
      exact he
  have hi : (((s:ℂ)*τ)*z).im = τ*(s*z.im) := by
    simp only [mul_im,mul_re,ofReal_im,ofReal_re]
    ring
  have him : 0 ≤ (((s:ℂ)*τ)*z).im := (mul_nonneg g.step.le ha).trans_eq hi.symm
  have hmax : (((s:ℂ)*τ)*z).im ≤ Real.pi := by
    rw [hi,← g.cutoff]
    exact mul_le_mul_of_nonneg_left hb g.step.le
  have hz' : (s:ℂ)*τ*z = 0 := exp_inj_of_neg_pi_lt_of_le_pi
    ((neg_lt_zero.mpr Real.pi_pos).trans_le him) hmax
    (by simpa using neg_lt_zero.mpr Real.pi_pos) (by simpa using Real.pi_pos.le)
    (by rw [hq,exp_zero])
  have hτ : (τ:ℂ) ≠ 0 := by exact_mod_cast g.step.ne'
  have hs' : (s:ℂ) ≠ 0 := by rcases hs with rfl|rfl <;> simp
  have hh := (mul_eq_zero.mp hz').resolve_left (mul_ne_zero hs' hτ)
  subst z
  simp at hc

theorem Sector.no_pole (g : Sector τ δ R θ) : sheet τ δ R θ ⊆ {(1:ℂ)}ᶜ := by
  rintro z (hz|⟨w,hw,rfl⟩)
  · exact (sub_ne_zero.mp (disc_ne_one hz)).symm
  · rcases hw with hw|hw
    · exact g.patch_ne_one (s := 1) (.inl rfl) (by simpa using hw)
    · exact g.patch_ne_one (s := -1) (.inr rfl) (by simpa using hw)

#print axioms Sector.no_pole

end NonLocalLib.Application.H9Continue
