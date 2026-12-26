module

public import NonLocalLib.Application.H9ContinueErrorRegion
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Compact normalized symbols and their fractional powers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

theorem Stable.direction_arg (a : Stable k α cfl β θ) (h : |φ| ≤ θ) :
    arg (direction φ) = φ := by
  have hφ := abs_lt.mp (lt_of_le_of_lt h a.limit)
  rw [direction,← log_im,log_exp (by simpa using hφ.1) (by simpa using hφ.2.le)]
  simp

theorem Stable.direction_slit (a : Stable k α cfl β θ) (h : |φ| ≤ θ) :
    direction φ ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg,a.direction_arg h]
  exact ⟨((le_abs_self _).trans_lt (h.trans_lt a.limit)).ne,exp_ne_zero _⟩

theorem Stable.direction_power (a : Stable k α cfl β θ) (h : |φ| ≤ θ) :
    (direction φ)^(α:ℂ) ∈ slitPlane := by
  apply power_angle (z := direction φ) (exp_ne_zero _) a.pos
  rw [a.direction_arg h]
  exact (mul_le_mul_of_nonneg_right h a.pos.le).trans_lt a.angular

theorem Stable.normal_slit (a : Stable k α cfl β θ) (hp : (r,φ) ∈ region θ) :
    normal k r φ ∈ slitPlane := by
  rcases (a.bounds hp).1.eq_or_lt with h|h
  · rw [← h,normal,show point 0 φ = 0 by simp [point],ratio_one a.order,mul_one]
    exact a.direction_slit (a.bounds hp).2.2
  obtain ⟨d,g,hs⟩ := a.region_sheet hp h
  have hh := g.symbol_slit (a.test _ _ _ g).1 a.order a.six _ hs
  rw [← positive_slit h,normal_eq,discrete]
  simpa [symbol] using hh

theorem Stable.normal_power (a : Stable k α cfl β θ) (hp : (r,φ) ∈ region θ) :
    (normal k r φ)^(α:ℂ) ∈ slitPlane ∨ cfl ∧
      β < ‖discrete k (point r φ)‖^α := by
  rcases (a.bounds hp).1.eq_or_lt with h|h
  · left
    rw [← h,normal,show point 0 φ = 0 by simp [point],ratio_one a.order,mul_one]
    exact a.direction_power (a.bounds hp).2.2
  obtain ⟨d,g,hs⟩ := a.region_sheet hp h
  have hh := (a.test _ _ _ g).2 _ hs
  rw [← positive_power h,normal_eq]
  exact hh

def values (k : ℕ) (θ : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => normal k p.1 p.2) '' region θ ∪ direction '' Icc (-θ) θ

theorem values_compact (k : ℕ) (θ : ℝ) : IsCompact (values k θ) :=
  ((region_compact θ).image (normal_continuous k)).union
    (isCompact_Icc.image (by unfold direction; fun_prop))

theorem Stable.values_slit (a : Stable k α cfl β θ) : values k θ ⊆ slitPlane := by
  rintro _ (⟨⟨r,φ⟩,hp,rfl⟩|⟨φ,hφ,rfl⟩)
  · exact a.normal_slit hp
  · exact a.direction_slit (abs_le.mpr hφ)

theorem values_bounds (a : Stable k α cfl β θ) {F : ℂ → ℂ}
    (hf : ContinuousOn F slitPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ values k θ, ‖F w‖ ≤ C := by
  obtain ⟨C,h⟩ := (values_compact k θ).exists_bound_of_continuousOn (hf.mono a.values_slit)
  exact ⟨max 1 C,lt_max_of_lt_left zero_lt_one,fun w hw => (h w hw).trans (le_max_right _ _)⟩

theorem values_lipschitz (a : Stable k α cfl β θ) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F slitPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ values k θ, ∀ u ∈ values k θ, ‖F w - F u‖ ≤ C * ‖w-u‖ := by
  have hl : LocallyLipschitzOn (values k θ) F := by
    intro w hw
    have ht : ContDiffAt ℂ 1 F w :=
      ((hf.analyticOnNhd isOpen_slitPlane) w (a.values_slit hw)).contDiffAt
    obtain ⟨C,s,hs,hC⟩ := ht.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,hC⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact (values_compact k θ)
  refine ⟨max 1 L,lt_max_of_lt_left zero_lt_one,fun w hw u hu => ?_⟩
  rw [← dist_eq_norm,← dist_eq_norm]
  exact (hL.dist_le_mul w hw u hu).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem order_transfer (a : Stable k α cfl β θ) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F slitPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ r φ : ℝ, (r,φ) ∈ region θ →
      ‖F (normal k r φ) - F (direction φ)‖ ≤ C * r^k := by
  obtain ⟨C,hp,h⟩ := values_lipschitz a hf
  refine ⟨C * (Real.exp (cutoffRadius 1 θ))^k,by positivity,fun r φ hr => ?_⟩
  have hn : normal k r φ ∈ values k θ := .inl ⟨(r,φ),hr,rfl⟩
  have hd : direction φ ∈ values k θ := .inr ⟨φ,abs_le.mp (a.bounds hr).2.2,rfl⟩
  rw [mul_assoc]
  exact (h _ hn _ hd).trans (mul_le_mul_of_nonneg_left
    (normal_error a.order (a.bounds hr).1 (a.bounds hr).2.1 φ) hp.le)

#print axioms order_transfer

end NonLocalLib.Application.H9Continue
