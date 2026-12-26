module

public import NonLocalLib.Application.H9ContinueFirstTransfer
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The uncorrected backward-Euler endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

variable [CompleteSpace E] {Y : ℕ → ℝ → E} {U AU : ℕ → E} {v₀ Av : E}
  {u₀ : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

theorem Admissible.first_solve (g : Admissible 1 τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) (h : WeakTimeDerivatives Y 1 (n*τ))
    (hv : graph M v₀ Av) (hU : ∀ j ≤ n, graph M (U j) (AU j))
    (h₀ : U 0 = v₀) (ha₀ : AU 0 = Av)
    (step : ∀ j, 0 < j → j ≤ n →
      SubStep 1 τ α 0 v₀ Av (init Y) (samples (Y 0) τ) U AU u₀ b j) :
    U n - v₀ =
      discretePulse M 1 1 α θ τ (n*τ) (correctedConstant 1 u₀) (Av+Y 0 0) +
      transfer (discreteResponse M 1 τ α) (fun j => taylorTail (Y 1) 1 (j*τ)) n := by
  have hs : ∀ j ≤ n, conv (weights 1 τ α) (fun i => U i-v₀) j - (AU j-Av) =
      constantSample 1 u₀ (Av+Y 0 0) j + taylorTail (Y 1) 1 (j*τ) := by
    intro j hj
    rw [sub_equation h₀ ha₀ step j hj,subRemainder,taylor_integral (Y 1) 0]
    simp only [taylorSample,startSample,Finset.range_zero,Finset.sum_empty,add_zero,
      sub_zero,samples,Nat.cast_zero,zero_mul,divided,pow_zero,Nat.factorial_zero,
      Nat.cast_one,div_one,one_smul]
    rw [h.primitive 0 (by decide) _ (sample_range g.sector.step hj),add_sub_cancel_left]
  have he := g.solve (W := fun j => U j-v₀) (AW := fun j => AU j-Av)
    (fun j hj => (hU j hj).sub hv) hs
  rw [← show discreteResponse M 1 τ α = coeff (response 1 τ α (inverseAt M)) from rfl] at he
  rw [he,transfer_add,g.constant_mode]

omit [CompleteSpace E] in
theorem mild_first (M : Submodule ℂ (E × E)) (α θ t : ℝ)
    (v Av : E) (Y : ℕ → ℝ → E) :
    mild M 1 α θ v Av 0 0 Y t - v =
    exactPulse M 1 α θ t (Av+Y 0 0) +
    ∫ s in Ioo 0 t, exactPulse M 1 α θ (t-s) (Y 1 s) := by
  simp only [mild,smul_zero,map_zero,map_add,sum_range_one,zero_add,add_zero]
  abel

theorem first_order (ha : 0 < α) (ha' : α < 1) (hm : sectorial M)
    (h₁₆ : atOne 1 (fun z => mu 1 u₀ z - 1)) (b : ℕ → ℕ → ℂ) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), ∃ C : ℝ, 0 < C ∧
    ∀ T τ : ℝ, 0 < τ → ∀ n : ℕ, 0 < n → n*τ ≤ T →
    ∀ Y : ℕ → ℝ → E, WeakTimeDerivatives Y 1 T →
    IntegrableOn (weighted (n*τ) (α-1) (Y 1)) (Ioo 0 (n*τ)) →
    ∀ v Av : E, graph M v Av →
    ∀ U AU : ℕ → E, (∀ j ≤ n, graph M (U j) (AU j)) → U 0 = v → AU 0 = Av →
    (∀ j, 0 < j → j ≤ n →
      SubStep 1 τ α 0 v Av (init Y) (samples (Y 0) τ) U AU u₀ b j) →
    ‖U n - mild M 1 α θ v Av 0 0 Y (n*τ)‖ ≤ C*τ^1 *
      ((n*τ)^(α-1)*‖Av+Y 0 0‖ + weightedNorm (n*τ) (α-1) (Y 1)) := by
  filter_upwards [stable_sub le_rfl (by decide) ha ha'] with θ h
  have hf : atOne 1 (defect 1 1 (correctedConstant 1 u₀)) := by
    rw [corrected_defect]
    exact h₁₆
  have hi := mode_order h hm le_rfl zero_lt_one (constant_continuous _ _) hf
  have hc := (integrated_mode h hm le_rfl zero_lt_one (constant_continuous _ _) hi).uniform
  obtain ⟨L,hL,hl⟩ := lag_bound_sub h hm le_rfl zero_lt_one ha'
  obtain ⟨C,hC,hc⟩ := ((eventually_ge_atTop L).and hc).exists
  refine ⟨C,hL.trans_le hC,fun _ τ hτ n hn ht Y hY hw v Av hv U AU hU h₀ ha₀ step => ?_⟩
  have hg := on_grid hτ hn
  have hs : smallStep M α False 0 τ := False.elim
  have g := h.admissible hm zero_lt_one hs (h.grid hτ hg)
  have hy := hY.restrict ht
  have hD := hy.last (hτ.trans_le hg) (sub_nonpos.mpr ha'.le) hw
  rw [← sub_sub_sub_cancel_right (U n) _ v,g.first_solve hy hv hU h₀ ha₀ step,
    mild_first,first_exchange _ hτ hD]
  refine error_add (by simpa only [Nat.cast_one] using hc.initial hτ hg hs (Av+Y 0 0))
    (integral_est (first_integrable _ n τ hD) (exactPulse_meas h hm hD 1) hw ?_)
  intro s hst
  have hx := sub_pos.mpr hst.2
  exact lag_est_apply ((hl τ hτ hs n (n*τ-s) hx (sub_le_self _ hst.1.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
      (Real.rpow_nonneg hx.le _))) _

#print axioms first_order

end NonLocalLib.Application.H9Continue
