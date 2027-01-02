module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormBasic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From the tested positive sign to the convex energy inequality
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

theorem pairing (hm : Measurable k) (hk : ∀ z, 0 ≤ k z)
    (hu : u ∈ domain μ Ω k) (hv : v ∈ domain μ Ω k) :
    Integrable (product k u v) (μ.prod μ) := by
  have h (u : Space μ) : Measurable fun z : X × X => u z.1-u z.2 :=
    ((Lp.stronglyMeasurable u).measurable.comp measurable_fst).sub
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  apply (hu.2.add hv.2).mono' (((h u).mul (h v)).mul hm).aestronglyMeasurable
  filter_upwards with z
  simp only [Pi.mul_apply,integrand,Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hk z)]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hk z)
  nlinarith only [sq_nonneg (|u z.1-u z.2| - |v z.1-v z.2|),sq_abs (u z.1-u z.2),
    sq_abs (v z.1-v z.2),sq_nonneg (u z.1-u z.2),sq_nonneg (v z.1-v z.2)]

theorem Weak.supports {p : Space μ} (he : Weak Ω k u p)
    (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) :
    Ascending.Supports (domain μ Ω k) (energy k) u p := by
  refine ⟨he.1,?_⟩
  intro y hy
  have hself : form k u u = energy k u := by simp only [form,energy,product,integrand,sq]
  rw [inner_sub_left,he.2 _ he.1,he.2 _ hy,hself]
  have hI := pairing hm hk he.1 hy
  have hb : 2*form k u y ≤ energy k u + energy k y := by
    rw [form,energy,energy,← integral_const_mul,← integral_add he.1.2 hy.2]
    apply integral_mono (hI.const_mul _) (he.1.2.add hy.2)
    intro z
    simp only [product,integrand,Pi.add_apply]
    linarith only [mul_nonneg (sq_nonneg ((u z.1-u z.2)-(y z.1-y z.2))) (hk z)]
  linarith only [hb]

end NonLocalLib.Kernel.JumpForm
