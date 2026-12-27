module

public import NonLocalLib.Application.G8InteriorSchauder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional derivatives from the Sobolev graph closure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem zero_outside (h : Test U ψ) (hy : y ∉ U) : ψ y = 0 := by
  by_contra hn
  exact hy (h.inside (subset_closure hn))

omit [FiniteDimensional ℝ E] in
theorem compact_product {f : E → ℝ} (h : Test U ψ) (hc : Continuous f) :
    Integrable (fun y => ψ y * f y) μ :=
  (h.smooth.continuous.mul hc).integrable_of_hasCompactSupport h.compact.mul_right

theorem ordinary_parts {w : E → ℝ} (hf : ContDiff ℝ 1 w)
    (h : Test U ψ) (hi : U ⊆ Ω) (v : E) :
    (∫ y in Ω, ψ y * fderiv ℝ w y v ∂μ) = -∫ y in Ω, w y * directional ψ v y ∂μ := by
  have h₁ := compact_product (μ:=μ) (h.diff v) hf.continuous
  have h₂ := compact_product (μ:=μ) (f:=fun y => fderiv ℝ w y v) h
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h₃ := compact_product (μ:=μ) h hf.continuous
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [zero_outside h (mt (@hi y) hy),zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [zero_outside (h.diff v) (mt (@hi y) hy),mul_zero])]
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=v) (f:=ψ) (g:=w)
    (μ:=μ) h₁ h₂ h₃ (fun y _ => h.smooth.differentiable (by simp) y)
    (fun y _ => hf.differentiable (by simp) y)
  simp_rw [mul_comm (w _),directional]
  exact hh

theorem closed_parts (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : Test U ψ) (hi : U ⊆ Ω) (v : E) (hf : f ∈ hPairs m) :
    (∫ y in Ω, ψ y * f.2 y v ∂μ) = -∫ y in Ω, f.1 y * directional ψ v y ∂μ := by
  have hp := compact_l2 (μ:=μ) ho hb h.smooth.continuous
  have hq := compact_l2 (μ:=μ) ho hb (h.diff v).smooth.continuous
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  let L := ev.compLpL 2 m
  let S := {x : 𝓥 × 𝓓 | ⟪L x.2,hp.toLp ψ⟫ = -⟪x.1,hq.toLp (directional ψ v)⟫}
  have he (x : 𝓥 × 𝓓) : x ∈ S ↔
      (∫ y in Ω, ψ y * x.2 y v ∂μ) = -∫ y in Ω, x.1 y * directional ψ v y ∂μ := by
    simp only [S,mem_ofPred_eq,L2.inner_def]
    have h₁ : (∫ y, ⟪L x.2 y,hp.toLp ψ y⟫ ∂m) = ∫ y in Ω, ψ y * x.2 y v ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp.coeFn_toLp,ev.coeFn_compLpL x.2] with y hy hy'
      change ⟪ev.compLpL 2 m x.2 y,hp.toLp ψ y⟫ = _
      rw [hy,hy',Real.inner_apply,mul_comm]
      rfl
    have h₂ : (∫ y, ⟪x.1 y,hq.toLp (directional ψ v) y⟫ ∂m) =
        ∫ y in Ω, x.1 y * directional ψ v y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hq.coeFn_toLp] with y hy
      rw [hy,Real.inner_apply,mul_comm]
    rw [h₁,h₂]
  have hc : IsClosed S := isClosed_eq
    ((L.continuous.comp continuous_snd).inner (𝕜:=ℝ) continuous_const)
    (continuous_fst.inner (𝕜:=ℝ) continuous_const).neg
  apply (he f).mp
  refine closure_minimal (s:=(smoothPairs m : Set (𝓥 × 𝓓))) ?_ hc hf
  rintro x ⟨w,hw,hx,hx'⟩
  apply (he x).mpr
  have h₁ : (∫ y in Ω, ψ y * x.2 y v ∂μ) = ∫ y in Ω, ψ y * fderiv ℝ w y v ∂μ :=
    integral_congr_ae (by filter_upwards [hx'] with y hy; rw [hy])
  rw [h₁,ordinary_parts hw h hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

end NonLocalLib.Application.G8.WeightedEq
