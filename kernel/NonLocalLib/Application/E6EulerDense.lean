module

public import NonLocalLib.Application.E6EulerRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Global L¹ convergence along a sequence of resolvent outputs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerDense
open MeasureTheory Real Filter Set Topology E6Mild E6MildTests E6StepMoment
open E5Tests E6EulerDefect NonLocalLib.Kernel ImplicitFlow ContractiveExtension

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {m : ℝ}

theorem scheffe {u : ℕ → Lp ℝ 1 ν} {f : Lp ℝ 1 ν}
    (h : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hb : ∀ n, (∫ x, |u n x| ∂ν) ≤ ∫ x, |f x| ∂ν) :
    Tendsto (fun n => dist (u n) f) atTop (𝓝 0) := by
  let g := fun n x => |u n x-f x| - |u n x|
  have hf := L1.integrable_coeFn f
  have hu (n : ℕ) := L1.integrable_coeFn (u n)
  have hg (n : ℕ) : Integrable (g n) ν :=
    (((hu n).sub hf).abs).sub (hu n).abs
  have hd (n : ℕ) : ∀ᵐ x ∂ν, ‖g n x‖ ≤ |f x| := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_le]
    unfold g
    have h₁ := abs_sub_abs_le_abs_sub (u n x) (u n x-f x)
    rw [sub_sub_cancel] at h₁
    exact ⟨by linarith only [h₁], by linarith only [abs_sub (u n x) (f x)]⟩
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (-|f x|)) := by
    filter_upwards [h] with x hx
    simpa only [sub_self,abs_zero,zero_sub,g] using
      ((hx.sub_const (f x)).abs.sub hx.abs)
  have h₀ := (tendsto_integral_of_dominated_convergence _
    (fun n => (hg n).aestronglyMeasurable) hf.abs hd hl).add_const (∫ x, |f x| ∂ν)
  rw [integral_neg,neg_add_cancel] at h₀
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h₀
  intro n
  rw [E6EulerComparison.dist_eq,OrderGap.distance]
  have h₁ : Integrable (fun x => |u n x-f x|) ν := ((hu n).sub hf).abs
  unfold g
  rw [integral_sub h₁ (hu n).abs]
  linarith only [hb n]

theorem subseq {u : ℕ → Lp ℝ 1 ν} {f : Lp ℝ 1 ν}
    (hm : 0 < m) (hi : ∀ n, Integrable (loss m (u n) f) ν)
    (ht : Tendsto (fun n => ∫ x, loss m (u n) f x ∂ν) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, ∀ᵐ x ∂ν, Tendsto (fun n => u (s n) x) atTop (𝓝 (f x)) := by
  let g := fun n => (hi n).toL1 _
  have he (n : ℕ) : (g n : X → ℝ) =ᵐ[ν] loss m (u n) f := (hi n).coeFn_toL1
  have hg : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply ht.congr'
    exact Eventually.of_forall fun n => by
      simp only [sub_zero,L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [he n] with x hx
      rw [hx,Real.norm_eq_abs,abs_of_nonneg (nn hm _ _ _)]
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine ⟨s,?_⟩
  filter_upwards [hs,ae_all_iff.mpr he,Lp.coeFn_zero ℝ 1 ν] with x hx hx' hz
  rw [hz,Pi.zero_apply] at hx
  exact E6EulerRange.point hm (hx.congr' (Eventually.of_forall fun n => hx' (s n)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {σ c ε : ℝ} {J : Resolver μ}

theorem near (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hJ : Stationary μ (jumps μ σ c) m J) (f : bounded μ) (hε : 0 < ε) :
    ∃ h > (0:ℝ), dist (J h f).val f.val < ε := by
  obtain ⟨B,hB,hb⟩ := E6StepMoment.bound f
  choose r hr hi hd using fun n => E6EulerRange.approx hσ hc hm hJ f hB hb
    (E6Dissipation.ε_pos n)
  let u := fun n => (J (r n) f).val
  have ht : Tendsto (fun n => ∫ x, loss m (u n) f.val x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (nn hm (u n) f.val)) hd
    simpa only [mul_zero] using E6Dissipation.ε_lim.const_mul
      (1+2*((∫ x, |f.val x| ∂μ)+B))
  obtain ⟨s,hs⟩ := subseq hm hi ht
  have hu (n : ℕ) : (∫ x, |u (s n) x| ∂μ) ≤ (∫ x, |f.val x| ∂μ) := by
    obtain ⟨G,hG⟩ := hJ _ (hr (s n)) f
    simpa only [mass,rpow_one,u] using step_one hG (L1.integrable_coeFn _) hm (hr (s n))
  obtain ⟨n,hn⟩ := ((scheffe hs hu).eventually (gt_mem_nhds hε)).exists
  exact ⟨_,hr (s n),hn⟩

#print axioms near

end NonLocalLib.Application.E6EulerDense
