module

public import NonLocalLib.Application.E6CylinderTrace
public import NonLocalLib.Application.E6ContinueJumpCore
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The completed cylinder space and its continuous bottom trace

We use the actual energy completion in (3.7). The extension is
continuous by the oblique-ray bound, independently of boundary regularity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

open E6Continue.Spectral (dense_image intoClosure)

def tests (Ω : Set E) : Submodule ℝ (Space E → ℝ) where
  carrier := {u | Core Ω u}
  zero_mem' := Core.zero
  add_mem' := Core.add
  smul_mem' t _ hu := Core.scale hu t

def interior (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E)
    (hσ : σ ∈ Ioo (0:ℝ) 2) : tests Ω →ₗ[ℝ] Bulk μ where
  toFun a := lift μ hσ (show Core Ω a.val from a.property)
  map_add' a b := by
    have ha : Core Ω a.val := a.property
    have hb : Core Ω b.val := b.property
    apply Lp.ext
    filter_upwards [lift_ae (μ := μ) hσ (ha.add hb),
      Lp.coeFn_add (lift μ hσ ha) (lift μ hσ hb),
      lift_ae (μ := μ) hσ ha,lift_ae (μ := μ) hσ hb] with z h h₁ h₂ h₃
    change lift μ hσ (ha.add hb) z = (lift μ hσ ha + lift μ hσ hb) z
    rw [h,h₁,Pi.add_apply,h₂,h₃,ha.field_add hb]
  map_smul' t a := by
    have ha : Core Ω a.val := a.property
    apply Lp.ext
    filter_upwards [lift_ae (μ := μ) hσ (ha.scale t),
      Lp.coeFn_smul t (lift μ hσ ha),lift_ae (μ := μ) hσ ha] with z h h₁ h₂
    change lift μ hσ (ha.scale t) z = (t • lift μ hσ ha) z
    rw [h,h₁,Pi.smul_apply,h₂,ha.field_scale t]

def bottom (μ : Measure E) [μ.IsAddHaarMeasure]
    (hb : Bornology.IsBounded Ω) : tests Ω →ₗ[ℝ] Lp ℝ 2 (μ.restrict Ω) where
  toFun a := traceTest μ hb (show Core Ω a.val from a.property)
  map_add' a b := by
    have ha : Core Ω a.val := a.property
    have hc : Core Ω b.val := b.property
    apply Lp.ext
    filter_upwards [traceTest_ae (μ := μ) hb (ha.add hc),
      Lp.coeFn_add (traceTest μ hb ha) (traceTest μ hb hc),
      traceTest_ae (μ := μ) hb ha,traceTest_ae (μ := μ) hb hc] with x h h₁ h₂ h₃
    change traceTest μ hb (ha.add hc) x = (traceTest μ hb ha + traceTest μ hb hc) x
    rw [h,h₁,Pi.add_apply,h₂,h₃]
    rfl
  map_smul' t a := by
    have ha : Core Ω a.val := a.property
    apply Lp.ext
    filter_upwards [traceTest_ae (μ := μ) hb (ha.scale t),
      Lp.coeFn_smul t (traceTest μ hb ha),traceTest_ae (μ := μ) hb ha] with x h h₁ h₂
    change traceTest μ hb (ha.scale t) x = (t • traceTest μ hb ha) x
    rw [h,h₁,Pi.smul_apply,h₂]
    rfl

/-- Completion of smooth cylinder tests in the energy norm. The embedding
into ambient L² realizes zero extension of the weighted gradients. -/
abbrev chamber (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E)
    (hσ : σ ∈ Ioo (0:ℝ) 2) := (LinearMap.range (interior μ Ω hσ)).topologicalClosure

def embed (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E)
    (hσ : σ ∈ Ioo (0:ℝ) 2) : tests Ω →ₗ[ℝ] chamber μ Ω hσ :=
  intoClosure (interior μ Ω hσ)

theorem dense (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E)
    (hσ : σ ∈ Ioo (0:ℝ) 2) : DenseRange (embed μ Ω hσ) :=
  dense_image _

def tr (μ : Measure E) [μ.IsAddHaarMeasure] (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) : chamber μ Ω hσ →L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  (bottom μ hb).extendOfNorm (embed μ Ω hσ)

variable [Nontrivial E]

theorem tr_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (a : tests Ω) :
    tr μ hb hσ (embed μ Ω hσ a) = bottom μ hb a := by
  obtain ⟨C,_,hc⟩ := trace_bound μ ho hb hσ
  exact LinearMap.extendOfNorm_eq (dense μ Ω hσ)
    ⟨C,fun b => hc (show Core Ω b.val from b.property)⟩ a

theorem tr_test_ae (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (a : tests Ω) :
    ⇑(tr μ hb hσ (embed μ Ω hσ a)) =ᵐ[ν₀] foot a.val := by
  rw [tr_test ho]
  exact traceTest_ae hb (show Core Ω a.val from a.property)

end NonLocalLib.Application.E6Cylinder
