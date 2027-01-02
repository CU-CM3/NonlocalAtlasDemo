module

public import NonLocalLib.Kernel.PhaseForm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Phase uniqueness for monotone diffusion without advection

The equation is tested in its integrated weak form. The primitive
vanishes before the phase difference is used as a test, so a phase
only needs to be an admissible spatial test at almost every time.
No uniqueness of a selection from a vertical graph is assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ConservedPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.DissipativePrimitive

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

structure Curve (μ : Measure X) (G : Type*) where
  u : ℝ → H μ
  m : ℝ → H μ
  q : ℝ → H μ
  du : ℝ → G
  dm : ℝ → G

def time (T : ℝ) := (volume : Measure ℝ).restrict (Icc 0 T)
instance time_finite (T : ℝ) : IsFiniteMeasure (time T) := by unfold time; infer_instance

structure Evolution (A : Grad μ G) (K : X → X → ℝ) (γ : ℝ → ℝ → Prop)
    (T : ℝ) (c : Curve μ G) : Prop where
  trace : ContinuousOn c.u (Icc 0 T)
  gradient : IntervalIntegrable c.dm volume 0 T
  space : ∀ᵐ t ∂time T, A.test (c.u t) (c.du t) ∧ A.test (c.m t) (c.dm t) ∧
    Chemical A K γ (c.u t) (c.m t) (c.q t)
  balance : ∀ t ∈ Icc 0 T, ∀ v d, A.test v d →
    ⟪c.u t - c.u 0,v⟫ = -⟪accum c.dm t,d⟫

variable {A : Grad μ G} {K : X → X → ℝ} {γ : ℝ → ℝ → Prop}
    {T : ℝ} {a b : Curve μ G}

theorem compare (hT : 0 ≤ T) (ha : Evolution A K γ T a)
    (hb : Evolution A K γ T b) (h0 : a.u 0 = b.u 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {v : H μ} {d : G} (hv : A.test v d) :
    ⟪a.u t-b.u t,v⟫ = -⟪accum (a.dm-b.dm) t,d⟫ := by
  have e₁ := ha.balance t ht v d hv
  have e₂ := hb.balance t ht v d hv
  rw [NonLocalLib.Kernel.DissipativePrimitive.sub hT ha.gradient hb.gradient ht]
  rw [h0] at e₁
  simp only [inner_sub_left] at e₁ e₂ ⊢
  linarith

variable [CompleteSpace G]

theorem uniqueness (hT : 0 < T) (hk : ∀ x y, 0 ≤ K x y) (hγ : Nondecreasing γ)
    (ha : Evolution A K γ T a) (hb : Evolution A K γ T b) (h0 : a.u 0 = b.u 0) :
    EqOn a.u b.u (Icc 0 T) ∧ a.dm =ᵐ[time T] b.dm := by
  have ht : ∀ᵐ t ∂time T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have hd : ∀ᵐ t ∂time T,
      ⟪accum (a.dm-b.dm) t,(a.dm-b.dm) t⟫ ≤ 0 := by
    filter_upwards [ht,ha.space,hb.space] with t h h₁ h₂
    have hp := potential_mono hk hγ h₁.1 h₂.1 h₁.2.2 h₂.2.2
    rw [real_inner_comm,compare hT.le ha hb h0 h (A.sub h₁.2.1 h₂.2.1)] at hp
    exact neg_nonneg.mp hp
  obtain ⟨he,hg⟩ := NonLocalLib.Kernel.DissipativePrimitive.zero (g := a.dm - b.dm) hT.le (ha.gradient.sub hb.gradient) hd
  refine ⟨Measure.eqOn_Icc_of_ae_eq volume hT.ne ?_ ha.trace hb.trace,
    hg.mono fun _ h => sub_eq_zero.mp h⟩
  filter_upwards [ht,ha.space,hb.space] with t h h₁ h₂
  have hp := compare hT.le ha hb h0 h (A.sub h₁.1 h₂.1)
  rw [he t h,inner_zero_left,neg_zero] at hp
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hp)

omit [CompleteSpace G] in
theorem chemical_difference (ha : Evolution A K γ T a) (hb : Evolution A K γ T b)
    (hu : EqOn a.u b.u (Icc 0 T)) :
    ∀ᵐ t ∂time T, ∀ v d, A.test v d → ⟪a.m t - b.m t,v⟫ = ⟪a.q t - b.q t,v⟫ := by
  filter_upwards [ha.space,hb.space,show ∀ᵐ t ∂time T, t ∈ Icc 0 T from
    ae_restrict_mem measurableSet_Icc] with t h₁ h₂ ht
  intro v d hv
  have e₁ := (h₁.2.2.2 v d hv).2
  have e₂ := (h₂.2.2.2 v d hv).2
  rw [hu ht] at e₁
  simp only [inner_sub_left] at e₁ e₂ ⊢
  linarith

end NonLocalLib.Kernel.ConservedPhase
