module

public import NonLocalLib.Application.E6ChamberFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order comparison with a shifted whole-space trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω} {p : tests (univ : Set E)}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

theorem uniform_deriv (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c x, deriv (cutoff c n) x ∈ Icc 0 C := by
  obtain ⟨C,hC,hc⟩ := E6Extension.sign_bound n
  refine ⟨C,hC,fun c x => ?_⟩
  have hd := (E6Extension.sign_c1 n).differentiable one_ne_zero (x-c)
  have hs : HasDerivAt (fun z : ℝ => z-c) 1 x := (hasDerivAt_id' x).sub_const _
  change deriv (SignTest.smooth n ∘ (fun z : ℝ => z-c)) x ∈ _
  rw [deriv_comp x hd hs.differentiableAt,hs.deriv,mul_one]
  exact ⟨(increasing n).deriv_nonneg,hc _⟩

theorem Flux.sign_at (hP : Flux Ω hσ h (U.val-Q) f) (hh : 0 < h)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : ℕ → tests everywhere} {b : ℕ → ℝ} (hp : ∀ k z, 0 ≤ (p k).val z + b k)
    (hq : Tendsto (fun n => interior volume univ hσ (p n)) atTop (𝓝 Q))
    (ht : ∀ᵐ x : E, Tendsto (fun k => foot (p k).val x + b k) atTop (𝓝 (w x)))
    (n : ℕ) : (∫ x, f x * smooth n (tr volume hb hσ U x - w x) ∂ν₀) ≤ 0 := by
  obtain ⟨a,ha,hf⟩ := recovery ho hb U
  obtain ⟨C,hC,hd⟩ := uniform_deriv n
  have h₁ : Tendsto (fun k => ∫ x, f x * smooth n
      (foot (a k).val x - (foot (p k).val x + b k)) ∂ν₀) atTop
      (𝓝 (∫ x, f x * smooth n (tr volume hb hσ U x - w x) ∂ν₀)) := by
    have hc := SignTest.continuous n
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun k => ?_)
      hP.finite.norm (fun k => Eventually.of_forall fun x => ?_) ?_
    · have h₁ := (show Core Ω (a k).val from (a k).property).foot_cont
      have h₂ := (show Core univ (p k).val from (p k).property).foot_cont
      exact hP.finite.aestronglyMeasurable.mul
        (hc.comp (h₁.sub (h₂.add continuous_const))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (SignTest.unit n _)
    · filter_upwards [hf,ht.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hy
      exact tendsto_const_nhds.mul ((hc.tendsto _).comp (hx.sub hy))
  have hy : Tendsto (fun k => interior volume Ω hσ (a k)) atTop (𝓝 U.val) :=
    tendsto_subtype_rng.mp ha
  have hz := hy.sub hq
  have h₂ := (((tendsto_const_nhds (x := U.val-Q)).sub hz).norm.mul
    (hz.norm.const_mul C)).const_mul h
  rw [sub_self,norm_zero,zero_mul,mul_zero] at h₂
  exact le_of_tendsto_of_tendsto h₁ h₂
    (Eventually.of_forall fun k => hP.approx hh (a k) (hp k) n hC (hd _))

end NonLocalLib.Application.E6Cylinder.Trajectories
