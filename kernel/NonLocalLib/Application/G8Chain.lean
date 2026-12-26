module

public import NonLocalLib.Application.G8Saturation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applying the contraction to a weighted Sobolev function

Calder and Slepčev, arXiv:1810.04351v2, (44), PDF p. 13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal ContDiff


namespace Saturation

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (l h : ℝ)
local notation "L" => Lp ℝ 2 ν
local notation "T" => Lp V 2 ν

theorem clip_mem [IsFiniteMeasure ν] (u : L) :
    MemLp (fun z => clamp l h (u z)) 2 ν := by
  have hs := ((smooth l h).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u))
  refine ((Lp.memLp u).norm.add (memLp_const (p := 2) ‖clamp l h 0‖)).mono'
    hs.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  change ‖clamp l h (u z)‖ ≤ ‖u z‖ + ‖clamp l h 0‖
  have hi := contraction l h (u z) 0
  rw [sub_zero] at hi
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hi _)

def clip [IsFiniteMeasure ν] (u : L) : L := (clip_mem l h u).toLp _

theorem coe_clip [IsFiniteMeasure ν] (u : L) :
    ⇑(clip l h u) =ᵐ[ν] (fun z => clamp l h (u z)) := (clip_mem l h u).coeFn_toLp

theorem clip_continuous [IsFiniteMeasure ν] :
    Continuous (clip l h : L → L) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro u v
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (clip l h u) (clip l h v),Lp.coeFn_sub u v,
    coe_clip l h u,coe_clip l h v] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄]
  exact contraction _ _ _ _

theorem scale_norm (s : ℝ) (v : V) : ‖speed l h s • v‖ ≤ ‖v‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_speed l h s)

theorem scale_mem (u : L) (v : T) : MemLp (fun z => speed l h (u z) • v z) 2 ν := by
  have hs := (continuous_speed l h).comp_stronglyMeasurable (Lp.stronglyMeasurable u)
  exact (Lp.memLp v).mono (hs.smul (Lp.stronglyMeasurable v)).aestronglyMeasurable
    (Eventually.of_forall fun _ => scale_norm _ _ _ _)

def scale (u : L) (v : T) : T := (scale_mem l h u v).toLp _

theorem coe_scale (u : L) (v : T) :
    ⇑(scale l h u v) =ᵐ[ν] (fun z => speed l h (u z) • v z) :=
  (scale_mem l h u v).coeFn_toLp

theorem scale_contraction (u : L) (v w : T) :
    ‖scale l h u v - scale l h u w‖ ≤ ‖v-w‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (scale l h u v) (scale l h u w),Lp.coeFn_sub v w,
    coe_scale l h u v,coe_scale l h u w] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,← smul_sub]
  exact scale_norm _ _ _ _

theorem fixed_vector {U : ℕ → L} {u : L} (v : T)
    (hu : ∀ᵐ z ∂ν, Tendsto (fun n => U n z) atTop (𝓝 (u z))) :
    Tendsto (fun n => scale l h (U n) v) atTop (𝓝 (scale l h u v)) := by
  let Y := fun n => scale l h (U n) v - scale l h u v
  have hy (n) : ⇑(Y n) =ᵐ[ν] (fun z => speed l h (U n z) • v z - speed l h (u z) • v z) := by
    filter_upwards [Lp.coeFn_sub (scale l h (U n) v) (scale l h u v),
      coe_scale l h (U n) v,coe_scale l h u v] with z h₁ h₂ h₃
    simpa only [Pi.sub_apply,h₂,h₃] using h₁
  have hbound (n) : ∀ᵐ z ∂ν, ‖‖Y n z‖ ^ 2‖ ≤ 4 * ‖v z‖^2 := by
    filter_upwards [hy n] with z hz
    rw [hz, Real.norm_of_nonneg (sq_nonneg _)]
    refine (sq_minus _ _).trans ?_
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (scale_norm l h (U n z) (v z)) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (scale_norm l h (u z) (v z)) 2
    linarith
  have hlim : ∀ᵐ z ∂ν, Tendsto (fun n => ‖Y n z‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hu,ae_all_iff.mpr hy] with z hz he
    have ht := ((((continuous_speed l h).tendsto _).comp hz).smul
      (tendsto_const_nhds (x := v z))).sub_const (speed l h (u z) • v z)
    simp only [sub_self] at ht
    simpa only [he,Function.comp_def,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
      using ht.norm.pow 2
  have ht := tendsto_integral_of_dominated_convergence (fun z => 4 * ‖v z‖^2)
    (fun n => (Lp.memLp (Y n)).norm.integrable_sq.aestronglyMeasurable)
    ((Lp.memLp v).norm.integrable_sq.const_mul 4) hbound hlim
  rw [integral_zero] at ht
  have hsq : Tendsto (fun n => ‖Y n‖^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [sq_norm] using ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Y,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt

theorem scale_limit {U : ℕ → L} {u : L} {G : ℕ → T} {v : T}
    (hu : ∀ᵐ z ∂ν, Tendsto (fun n => U n z) atTop (𝓝 (u z)))
    (hv : Tendsto G atTop (𝓝 v)) :
    Tendsto (fun n => scale l h (U n) (G n)) atTop (𝓝 (scale l h u v)) := by
  have h₀ := fixed_vector l h v hu
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv h₀ ⊢
  have ht := hv.add h₀
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
  refine (dist_triangle _ (scale l h (U n) v) _).trans (add_le_add ?_ le_rfl)
  simpa only [dist_eq_norm] using scale_contraction l h (U n) (G n) v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E}
local notation "𝓥" => Lp ℝ 2 μ
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 μ

theorem smooth_chain [IsFiniteMeasure μ] {x : 𝓥 × 𝓓} (hx : x ∈ smoothPairs μ) :
    (clip l h x.1, scale l h x.1 x.2) ∈ smoothPairs μ := by
  obtain ⟨f,hf,hx₁,hx₂⟩ := hx
  refine ⟨clamp l h ∘ f,(smooth l h).comp hf,?_,?_⟩
  · filter_upwards [coe_clip l h x.1,hx₁] with z hz he
    rw [hz,he,Function.comp_apply]
  filter_upwards [coe_scale l h x.1 x.2,hx₁,hx₂] with z hz he hd
  rw [hz,he,hd]
  exact ((derivative l h (f z)).comp_hasFDerivAt z
    (hf.differentiable one_ne_zero z).hasFDerivAt).fderiv.symm

theorem chain [IsFiniteMeasure μ] {v : 𝓥} {G : 𝓓} (hx : (v,G) ∈ hPairs μ) :
    (clip l h v, scale l h v G) ∈ hPairs μ := by
  obtain ⟨X,hX,ht⟩ := approximated hx
  rw [nhds_prod_eq] at ht
  have ht₁ : Tendsto (fun n => (X n).1) atTop (𝓝 v) := ht.fst
  obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht₁).exists_seq_tendsto_ae
  have ht₂ : Tendsto (fun n => (X (φ n)).2) atTop (𝓝 G) := ht.snd.comp hφ.tendsto_atTop
  have H := (clip_continuous l h).continuousAt.tendsto.comp (ht₁.comp hφ.tendsto_atTop)
  exact mem_closure_iff_seq_limit.mpr
    ⟨fun n => (clip l h (X (φ n)).1, scale l h (X (φ n)).1 (X (φ n)).2),
      fun n => smooth_chain l h (hX _),H.prodMk_nhds (scale_limit l h ha ht₂)⟩

end Saturation

end NonLocalLib.Application.G8.Balls.Variational
