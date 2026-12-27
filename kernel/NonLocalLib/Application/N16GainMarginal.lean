module

public import NonLocalLib.Application.N16GainIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Nonnegative double integrals and finite slices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

open C7Weighted

variable {J : C9.Space n × C9.Space n → ℝ}

theorem left_finite (hm : Measurable J) (hn : ∀ p, 0 ≤ J p)
    (hi : ∀ x, Integrable (fun y => J (x,y))) :
    Integrable J μ₂ ↔ Integrable (fun x => ∫ y, J (x,y)) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable, and_iff_right (Eventually.of_forall hi)]
  simp_rw [Real.norm_of_nonneg (hn _)]

theorem right_finite (hm : Measurable J) (hn : ∀ p, 0 ≤ J p)
    (hi : ∀ y, Integrable (fun x => J (x,y))) :
    Integrable J μ₂ ↔ Integrable (fun y => ∫ x, J (x,y)) := by
  rw [integrable_prod_iff' hm.aestronglyMeasurable, and_iff_right (Eventually.of_forall hi)]
  simp_rw [Real.norm_of_nonneg (hn _)]

/-- The actual (2.3) integrand, with the diagonal immaterial. -/
def slab (s : ℝ) (u w : X → ℝ) (p : X × X) :=
  radial s (p.2-p.1) * ((u p.2 - u p.1) * (w p.2 - w p.1))

def Gagliardo (s : ℝ) (u : X → ℝ) : Prop := Integrable (slab s u u) μ₂

def form (s : ℝ) (u w : X → ℝ) := ∫ p, slab s u w p ∂μ₂

theorem slab_meas (s : ℝ) (hu : Measurable u) (hw : Measurable w) :
    Measurable (slab s u w) := by unfold slab radial; fun_prop

theorem slab_nn (s : ℝ) (u : X → ℝ) (p : X × X) : 0 ≤ slab s u u p :=
  mul_nonneg (radial_nonneg _ _) (mul_self_nonneg _)

def shiftSlab (s : ℝ) (u : X → ℝ) (p : X × X) :=
  radial s p.2 * (u (p.1+p.2) - u p.1)^2

theorem change_slab (s : ℝ) (u : X → ℝ) :
    slab s u u ∘ (fun p : X × X => (p.1,p.1+p.2)) = shiftSlab s u := by
  ext1 p
  simp [slab, shiftSlab, sq]

theorem shift_finite (s : ℝ) (hu : Basic u) :
    Gagliardo s u ↔ Integrable (shiftSlab s u) μ₂ := by
  rw [Gagliardo, ← change_slab,
    (measurePreserving_prod_add volume volume).integrable_comp
      (slab_meas s hu.meas hu.meas).aestronglyMeasurable]

theorem shift_integral (s : ℝ) (hu : Basic u) :
    form s u u = ∫ p, shiftSlab s u p ∂μ₂ := by
  have hp := measurePreserving_prod_add (volume : Measure X) volume
  rw [form,← change_slab]
  have he := integral_map (μ := μ₂) hp.measurable.aemeasurable
    (slab_meas s hu.meas hu.meas).aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he

end NonLocalLib.Application.N16.Gain
