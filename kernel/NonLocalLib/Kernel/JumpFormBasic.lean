module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Zero exterior values and a nonnegative jump form
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

abbrev Space {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

def integrand (k : X × X → ℝ) (u : X → ℝ) (z : X × X) :=
  (u z.1-u z.2)^2 * k z

def product (k : X × X → ℝ) (u v : X → ℝ) (z : X × X) :=
  (u z.1-u z.2)*(v z.1-v z.2)*k z

def domain (μ : Measure X) (Ω : Set X) (k : X × X → ℝ) : Set (Space μ) :=
  {u | (∀ᵐ x ∂μ, x ∉ Ω → u x = 0) ∧ Integrable (integrand k u) (μ.prod μ)}

def energy (k : X × X → ℝ) (u : Space μ) :=
  ∫ z, integrand k u z ∂μ.prod μ

def form (k : X × X → ℝ) (u v : Space μ) :=
  ∫ z, product k u v z ∂μ.prod μ

def Weak (Ω : Set X) (k : X × X → ℝ) (u p : Space μ) :=
  u ∈ domain μ Ω k ∧ ∀ y ∈ domain μ Ω k, ⟪y,p⟫ = form k u y

theorem change {f g : X → ℝ} (k : X × X → ℝ) (he : f =ᵐ[μ] g) :
    integrand k f =ᵐ[μ.prod μ] integrand k g := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with z h1 h2
  simp only [integrand,h1,h2]

theorem realized {f : X → ℝ} (he : (u : X → ℝ) =ᵐ[μ] f)
    (hz : ∀ᵐ x ∂μ, x ∉ Ω → f x = 0) (hi : Integrable (integrand k f) (μ.prod μ)) :
    u ∈ domain μ Ω k ∧ energy k u = ∫ z, integrand k f z ∂μ.prod μ := by
  have hm := change k he
  refine ⟨⟨?_,hi.congr hm.symm⟩,integral_congr_ae hm⟩
  filter_upwards [he,hz] with x hx h
  exact fun ht => hx.trans (h ht)

theorem nonnegative (hk : ∀ z, 0 ≤ k z) (u : Space μ) : 0 ≤ energy k u :=
  integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hk z)

end NonLocalLib.Kernel.JumpForm
