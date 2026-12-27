module

public import NonLocalLib.Application.E6ChamberIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth fields on the full upper half-space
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

open Jets

omit [Nontrivial E] in
theorem realize_span (hσ : σ ∈ Ioo (0:ℝ) 2) (Y : E5Physical.Field E) (hY : Y ∈ smoothSpan E σ) :
    ∃ a : E6Cylinder.tests (univ : Set E), ∀ i, ⇑(Jets.read i Y) =ᵐ[cylinder E]
      fun z => slot i (interior volume univ hσ a z) := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨F,hd,hk,hf⟩ := hY
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
    have hu : Core univ (F ∘ e) :=
      ⟨hd.comp e.contDiff,hk.comp_homeomorph e.toHomeomorph,fun _ _ => mem_univ _⟩
    have he : (F ∘ e) ∘ WithLp.toLp 2 = F := rfl
    rw [← he] at hf
    refine ⟨⟨_,hu⟩,fun i => ?_⟩
    change _ =ᵐ[cylinder E] fun z => slot i (lift volume hσ hu z)
    filter_upwards [hf i,lift_ae (μ := volume) hσ hu] with z hz ht
    rw [hz,ht,coords hu]; rfl
  | zero =>
    refine ⟨0,fun i => ?_⟩
    rw [map_zero,show Jets.read i (0 : E5Physical.Field E) = 0 by cases i <;> rfl]
    filter_upwards [Lp.coeFn_zero ℝ 2 (cylinder E),Lp.coeFn_zero (Space E) 2 (cylinder E)]
      with x hx hy
    simp only [hx,hy,Pi.zero_apply,slot,inner_zero_left]
  | add Y Z _ _ hy hz =>
    obtain ⟨a,ha⟩ := hy
    obtain ⟨b,hb⟩ := hz
    refine ⟨a+b,fun i => ?_⟩
    rw [map_add,read_add]
    filter_upwards [ha i,hb i,Lp.coeFn_add (Jets.read i Y) (Jets.read i Z),
      Lp.coeFn_add (interior volume univ hσ a) (interior volume univ hσ b)] with z h₁ h₂ h₃ h₄
    rw [h₃,Pi.add_apply,h₁,h₂,h₄,Pi.add_apply]
    exact (inner_add_left _ _ _).symm
  | smul t Y _ hy =>
    obtain ⟨a,ha⟩ := hy
    refine ⟨t • a,fun i => ?_⟩
    rw [map_smul,read_smul]
    filter_upwards [ha i,Lp.coeFn_smul t (Jets.read i Y),
      Lp.coeFn_smul t (interior volume univ hσ a)] with z h₁ h₂ h₃
    rw [h₂,Pi.smul_apply,h₁,h₃,Pi.smul_apply]
    exact (real_inner_smul_left _ _ _).symm

theorem smooth_recovery (Z : Layer.Dir E hσ) :
    ∃ (a : ℕ → E6Cylinder.tests (univ : Set E)) (F : ℕ → Layer.Dir E hσ),
    Tendsto F atTop (𝓝 Z) ∧ ∀ n, Match (interior volume univ hσ (a n)) (F n) ∧
      Clock.HasTrace (F n) (foot (a n).val) := by
  have h := (le_of_eq (Jets.dir_eq_smooth E hσ)) Z.property
  obtain ⟨Y,hY,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose a ha using fun n => realize_span hσ (Y n) (hY n)
  choose F hf hg using fun n =>
    core_global (show Core univ (a n).val from (a n).property) hσ
  refine ⟨a,F,tendsto_subtype_rng.mpr (ht.congr' ?_),fun n => ⟨hf n,hg n⟩⟩
  exact Eventually.of_forall fun n => Jets.ext_field fun i => (ha n i).trans (hf n i).symm

end NonLocalLib.Application.E6Cylinder.Trajectories
