module

public import NonLocalLib.Kernel.DissipativePrimitive
public import NonLocalLib.Kernel.PairEnergy
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Testing a chemical potential with differences of two phases

The interaction is a form. Neither convolution with a constant nor
the integral of the bare singular kernel is needed. The scalar graph
may have vertical sections.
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

abbrev H (μ : Measure X) := Lp ℝ 2 μ

structure Grad (μ : Measure X) (G : Type*) [NormedAddCommGroup G] where
  test : H μ → G → Prop
  sub : ∀ {u v : H μ} {p q : G}, test u p → test v q → test (u-v) (p-q)

def Const (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ) : H μ :=
  (memLp_const c).toLp _

theorem const_ae (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ) :
    ⇑(Const μ c) =ᵐ[μ] fun _ => c := (memLp_const c).coeFn_toLp

def Nondecreasing (γ : ℝ → ℝ → Prop) : Prop :=
  ∀ ⦃r s a b⦄, γ r a → γ s b → 0 ≤ (a-b)*(r-s)

def selection (γ : ℝ → ℝ → Prop) (u q : H μ) := ∀ᵐ x ∂μ, γ (u x) (q x)

def increments (K : X → X → ℝ) (u v : H μ) (z : X × X) :=
  K z.1 z.2 * (u z.1 - u z.2) * (v z.1 - v z.2) / 2

def form (K : X → X → ℝ) (u v : H μ) :=
  ∫ z, increments K u v z ∂μ.prod μ

def Chemical (A : Grad μ G) (K : X → X → ℝ) (γ : ℝ → ℝ → Prop)
    (u m q : H μ) : Prop :=
  selection γ u q ∧ ∀ v d, A.test v d →
    Integrable (increments K u v) (μ.prod μ) ∧ ⟪m-q,v⟫ = form K u v

variable {A : Grad μ G} {K : X → X → ℝ} {γ : ℝ → ℝ → Prop}
    {u v m n q r : H μ}

omit [IsFiniteMeasure μ] in
theorem selection_mono (h : Nondecreasing γ) (ha : selection γ u q) (hb : selection γ v r) :
    0 ≤ ⟪q-r,u-v⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [ha,hb,Lp.coeFn_sub q r,Lp.coeFn_sub u v] with x hx hy hq hu
  rw [hq,hu,Pi.sub_apply,Pi.sub_apply,Real.inner_apply]
  exact h hx hy

omit [IsFiniteMeasure μ] in
theorem form_gap (hk : ∀ x y, 0 ≤ K x y)
    (ha : Integrable (increments K u (u-v)) (μ.prod μ))
    (hb : Integrable (increments K v (u-v)) (μ.prod μ)) :
    0 ≤ form K u (u-v) - form K v (u-v) := by
  rw [form,form,← integral_sub ha hb]
  apply integral_nonneg_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub u v),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub u v)] with z hx hy
  rw [Pi.zero_apply,increments,increments,hx,hy,Pi.sub_apply,Pi.sub_apply]
  have hp := mul_nonneg (hk z.1 z.2) (sq_nonneg ((u z.1-v z.1)-(u z.2-v z.2)))
  linarith only [hp]

omit [InnerProductSpace ℝ G] [IsFiniteMeasure μ] in
theorem potential_mono (hk : ∀ x y, 0 ≤ K x y) (hγ : Nondecreasing γ)
    {p p' : G} (hu : A.test u p) (hv : A.test v p')
    (ha : Chemical A K γ u m q) (hb : Chemical A K γ v n r) : 0 ≤ ⟪m-n,u-v⟫ := by
  obtain ⟨hi,he⟩ := ha.2 _ _ (A.sub hu hv)
  obtain ⟨hj,hf⟩ := hb.2 _ _ (A.sub hu hv)
  have hs := selection_mono hγ ha.1 hb.1
  simp only [inner_sub_left] at he hf hs ⊢
  linarith only [he,hf,hs,form_gap hk hi hj]

end NonLocalLib.Kernel.ConservedPhase
