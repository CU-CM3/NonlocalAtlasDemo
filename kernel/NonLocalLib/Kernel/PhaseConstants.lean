module

public import NonLocalLib.Kernel.ConservedPhase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stationary solutions and uniqueness when the graph is single-valued

For a spatially constant phase all bond differences vanish. Selection
uniqueness at that one value suffices to recover both auxiliary fields.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ConservedPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.DissipativePrimitive

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def flat (μ : Measure X) [IsFiniteMeasure μ] (G : Type*) [Zero G] (c s : ℝ) : Curve μ G :=
  ⟨fun _ => Const μ c,fun _ => Const μ s,fun _ => Const μ s,fun _ => 0,fun _ => 0⟩

variable {A : Grad μ G} {K : X → X → ℝ} {γ : ℝ → ℝ → Prop}
    {T c s : ℝ} {a b : Curve μ G}

theorem increments_zero (K : X → X → ℝ) (c : ℝ) (v : H μ) :
    increments K (Const μ c) v =ᵐ[μ.prod μ] fun _ => 0 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (const_ae μ c),
    Measure.quasiMeasurePreserving_snd.ae (const_ae μ c)] with z hx hy
  simp [increments,hx,hy]

omit [InnerProductSpace ℝ G] in
theorem flat_chemical (K : X → X → ℝ) (h : γ c s) :
    Chemical A K γ (Const μ c) (Const μ s) (Const μ s) := by
  constructor
  · filter_upwards [const_ae μ c,const_ae μ s] with x hc hs
    rwa [hc,hs]
  · intro v _ _
    refine ⟨(integrable_zero _ _ _).congr (increments_zero K c v).symm,?_⟩
    rw [form,integral_congr_ae (increments_zero K c v)]
    simp

theorem stationary (hA : ∀ r, A.test (Const μ r) 0) (K : X → X → ℝ) (T : ℝ) (h : γ c s) :
    Evolution A K γ T (flat μ G c s) := by
  refine ⟨continuousOn_const,intervalIntegrable_const,ae_of_all _ fun _ =>
    ⟨hA c,hA s,flat_chemical K h⟩,?_⟩
  intro t _ v d _
  simp [flat,accum]

omit [IsFiniteMeasure μ] in
theorem auxiliary (ha : Evolution A K γ T a) (hb : Evolution A K γ T b)
    (hu : EqOn a.u b.u (Icc 0 T))
    (hq : ∀ᵐ t ∂time T, ∀ᵐ x ∂μ, ∀ r s, γ (a.u t x) r → γ (a.u t x) s → r = s) :
    a.m =ᵐ[time T] b.m ∧ a.q =ᵐ[time T] b.q := by
  have hq' : a.q =ᵐ[time T] b.q := by
    filter_upwards [ha.space,hb.space,hq,show ∀ᵐ t ∂time T, t ∈ Icc 0 T from
        ae_restrict_mem measurableSet_Icc] with t h₁ h₂ h₃ ht
    apply Lp.ext
    filter_upwards [h₁.2.2.1,h₂.2.2.1,h₃] with x hx hy hs
    exact hs _ _ hx (hu ht ▸ hy)
  refine ⟨?_,hq'⟩
  filter_upwards [ha.space,hb.space,hq',chemical_difference ha hb hu] with t h₁ h₂ hq₀ he
  have hv := he _ _ (A.sub h₁.2.1 h₂.2.1)
  rw [hq₀,sub_self,inner_zero_left] at hv
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hv)

variable [CompleteSpace G]

theorem unique_flat (hT : 0 < T) (hA : ∀ r, A.test (Const μ r) 0)
    (hk : ∀ x y, 0 ≤ K x y) (hg : Nondecreasing γ)
    (hs : γ c s) (h₁ : ∀ r, γ c r → r = s)
    (ha : Evolution A K γ T a) (h₀ : a.u 0 = Const μ c) :
    (∀ t ∈ Icc 0 T, a.u t = Const μ c) ∧
    a.m =ᵐ[time T] (fun _ => Const μ s) ∧ a.q =ᵐ[time T] (fun _ => Const μ s) := by
  have hb := stationary hA K T hs
  have hu := (uniqueness hT hk hg ha hb h₀).1
  refine ⟨fun _ ht => hu ht,auxiliary ha hb hu ?_⟩
  filter_upwards [show ∀ᵐ t ∂time T, t ∈ Icc 0 T from ae_restrict_mem measurableSet_Icc]
    with t ht
  rw [hu ht]
  filter_upwards [const_ae μ c] with x hx
  change ∀ r s, γ (Const μ c x) r → γ (Const μ c x) s → r = s
  rw [hx]
  exact fun r q hr hq => (h₁ r hr).trans (h₁ q hq).symm

end NonLocalLib.Kernel.ConservedPhase
