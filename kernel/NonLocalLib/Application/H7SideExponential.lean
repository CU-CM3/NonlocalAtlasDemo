module

public import NonLocalLib.Application.H7SideSymbols
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform inverse-clock bounds up to the truncated rays
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}

def tick (x : ℂ) := Complex.exp x - 1

theorem tick_ne (hx : x ≠ 0) (hb : ‖x‖ ≤ 3*π/2) : tick x ≠ 0 := by
  intro h
  obtain ⟨n,rfl⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have hn : n ≠ 0 := by intro e; simp [e] at hx
  have ht : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [norm_mul,Complex.norm_intCast,norm_mul,Complex.norm_I,mul_one,norm_mul,
    Complex.norm_of_nonneg pi_pos.le,Complex.norm_ofNat] at hb
  linarith [mul_le_mul_of_nonneg_right ht pi_pos.le,pi_pos]

def ClockBound (D : ℝ) : Prop :=
  ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 3*π/2 →
    ‖(tick x)⁻¹ - x⁻¹‖ ≤ D ∧ ‖x‖*‖(tick x)⁻¹‖ ≤ D

theorem clock_bound : ∃ D : ℝ, 1 ≤ D ∧ ClockBound D := by
  let S := closedBall (0:ℂ) (3*π/2)
  have hm : S ∈ 𝓝 (0:ℂ) := closedBall_mem_nhds _ (by positivity)
  let F := dslope Complex.exp 0
  have hF : DifferentiableOn ℂ F S :=
    (Complex.differentiableOn_dslope hm).mpr Complex.differentiable_exp.differentiableOn
  have h₀ : F 0 = 1 := by simp [F,dslope_same,Complex.deriv_exp]
  have h₁ (x : ℂ) (hx : x ≠ 0) : F x = tick x / x := by
    simp [F,dslope_of_ne _ hx,slope_def_field,tick]
  have hn (x : ℂ) (hx : x ∈ S) : F x ≠ 0 := by
    by_cases e : x = 0
    · rw [e,h₀];exact one_ne_zero
    rw [h₁ x e]
    exact div_ne_zero (tick_ne e (by simpa [S] using hx)) e
  let G := fun x => (F x)⁻¹
  have hg : DifferentiableOn ℂ G S := hF.inv hn
  have hc : IsCompact S := isCompact_closedBall _ _
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn
    ((Complex.differentiableOn_dslope hm).mpr hg).continuousOn
  refine ⟨max 1 (max a b),le_max_left _ _,?_⟩
  intro x hx hr
  have hs : x ∈ S := by simpa [S] using hr
  have hj : G x = x*(tick x)⁻¹ := by simp [G,h₁ x hx,div_eq_mul_inv]
  have hl : dslope G 0 x = (tick x)⁻¹-x⁻¹ := by
    rw [dslope_of_ne _ hx,slope_def_field,hj,show G 0 = 1 by simp [G,h₀],sub_zero]
    field_simp
  have l := hb x hs
  have j := ha x hs
  rw [hl] at l
  rw [hj,norm_mul] at j
  exact ⟨l.trans ((le_max_right _ _).trans (le_max_right _ _)),
    j.trans ((le_max_left _ _).trans (le_max_right _ _))⟩

end NonLocalLib.Application.H7.OneSided
