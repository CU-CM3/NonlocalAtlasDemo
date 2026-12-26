module

public import NonLocalLib.Application.H9ContinueErrorUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Algebraic criteria and the extension from ζ → 1

Conditions (16) and (30) directly bound μ−1. Conditions (17),
(31), (32) bound a corrected moment minus a negative power of δ.
After clearing the pole, all have the same order k at ζ = 1.
Only a local bound is requested. Away from 1, compactness gives
the remaining estimate automatically.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {F : ℂ → ℂ}

def atOne (k : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (1:ℂ), ‖F z‖ ≤ C * ‖1-z‖^k

def defect (k m : ℕ) (F : ℂ → ℂ) (z : ℂ) := bdf k z ^ m * F z - 1

def criterion (k m : ℕ) (F : ℂ → ℂ) : Prop :=
  atOne (k-m) (fun z => F z - ((bdf k z)⁻¹)^m)

theorem criterion.clear (hk : 1 ≤ k) (hm : m ≤ k) (h : criterion k m F) :
    atOne k (defect k m F) := by
  obtain ⟨C,hC,h⟩ := h
  have hc := (factor_continuous k).continuousAt (x := 1)
  have hp : ∀ᶠ z in 𝓝 (1:ℂ), ‖factor k z‖ < 2 :=
    hc.norm.tendsto.eventually_lt_const (by rw [factor_one hk,norm_one]; norm_num)
  have hn : ∀ᶠ z in 𝓝 (1:ℂ), factor k z ≠ 0 :=
    hc.eventually_ne (by rw [factor_one hk]; exact one_ne_zero)
  refine ⟨2^m*C,by positivity,?_⟩
  filter_upwards [h,hp.filter_mono nhdsWithin_le_nhds,hn.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz h₂ h₃ h₄
  have hb : bdf k z ≠ 0 := by
    rw [bdf_factor]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h₄)) h₃
  have he : defect k m F z = bdf k z^m * (F z - ((bdf k z)⁻¹)^m) := by
    rw [defect,mul_sub,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hb)]
  rw [he,Complex.norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [bdf_factor,Complex.norm_mul,mul_pow]
  calc
    _ ≤ (‖1-z‖^m * 2^m) * (C * ‖1-z‖^(k-m)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h₂.le _) (by positivity)) (by positivity)
    _ = _ := by
      have hx : ‖1-z‖^k = ‖1-z‖^m * ‖1-z‖^(k-m) := by
        rw [← pow_add,Nat.add_sub_of_le hm]
      rw [hx]
      ring

theorem atOne.compact (h : atOne k F) (hd : ContinuousOn F {(1:ℂ)}ᶜ)
    {D : Set ℂ} (hc : IsCompact D) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, z ≠ 1 → ‖F z‖ ≤ C * ‖1-z‖^k := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhdsWithin_iff.mp h
  let T := D ∩ {z : ℂ | ε ≤ ‖1-z‖}
  have ht : IsCompact T := hc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hs : T ⊆ {(1:ℂ)}ᶜ := by
    intro z hz
    have hh : ε ≤ ‖1-z‖ := hz.2
    intro hn
    change z = 1 at hn
    rw [hn,sub_self,norm_zero] at hh
    exact he.not_ge hh
  obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn (hd.mono hs)
  let C := max L (B/ε^k)
  have hC : 0 < C := hL.trans_le (le_max_left _ _)
  refine ⟨C,hC,fun z hz hn => ?_⟩
  rcases lt_or_ge ‖1-z‖ ε with h|h
  · have hb : z ∈ Metric.ball (1:ℂ) ε := by
      rw [Metric.mem_ball,dist_comm,dist_eq_norm]
      exact h
    have hh : ‖F z‖ ≤ L * ‖1-z‖^k := hε ⟨hb,hn⟩
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (hB _ ⟨hz,h⟩).trans ?_
    exact ((div_le_iff₀ (pow_pos he k)).mp (le_max_right _ _ : B/ε^k ≤ C)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h k) hC.le)

theorem defect_continuous (k m : ℕ) (hd : ContinuousOn F {(1:ℂ)}ᶜ) :
    ContinuousOn (defect k m F) {(1:ℂ)}ᶜ :=
  (((bdf_continuous k).continuousOn.pow m).mul hd).sub continuousOn_const

theorem Stable.image_ne (a : Stable k α cfl β θ) (hp : (r,φ) ∈ region θ) (hr : 0 < r) :
    exp (-point r φ) ≠ 1 := by
  obtain ⟨_,g,hs⟩ := a.region_sheet hp hr
  exact g.no_pole hs

theorem atOne.scaled (a : Stable k α cfl β θ) (h : atOne k F) (hd : ContinuousOn F {(1:ℂ)}ᶜ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r φ : ℝ, 0 < r → (r,φ) ∈ region θ →
      ‖F (exp (-point r φ))‖ ≤ C * r^k := by
  have ht : Continuous (fun p : ℝ × ℝ => exp (-point p.1 p.2)) := by
    unfold point direction
    fun_prop
  obtain ⟨L,hL,h⟩ := h.compact hd ((region_compact θ).image ht)
  refine ⟨L*(Real.exp (cutoffRadius 1 θ))^k,by positivity,fun r φ hr hp => ?_⟩
  have h₁ := (point_norm hr.le φ).trans_le (a.bounds hp).2.1
  have h₂ := exponential_variation h₁
  rw [point_norm hr.le] at h₂
  refine (h _ (mem_image_of_mem _ hp) (a.image_ne hp hr)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ _) hL.le

#print axioms atOne.scaled

end NonLocalLib.Application.H9Continue
