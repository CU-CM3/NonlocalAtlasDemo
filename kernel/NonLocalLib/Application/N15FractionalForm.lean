module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# N15 · Fractional Dirichlet energy on the interaction region

Acosta and Borthagaray, arXiv:1507.08970v3 (2016), pp. 1 and 4–6,
equations (1.2), (2.1), (2.2).
https://arxiv.org/pdf/1507.08970v3

We work with representatives of functions on Euclidean space.
The zero exterior condition is almost everywhere. The singular quotient
is taken to be zero on the diagonal, as is its numerator there.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N15.Fractional
open MeasureTheory Set
open scoped Real

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {s : ℝ} {Ω : Set (Space n)} {u v w : Space n → ℝ}

def constant (n : ℕ) (s : ℝ) :=
  (2:ℝ) ^ (2*s) * s * Real.Gamma (s + (n:ℝ)/2) /
    (π ^ ((n:ℝ)/2) * Real.Gamma (1-s))

lemma constant_pos (n : ℕ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < constant n s := by
  have hp := hs.1
  have h₁ := Real.Gamma_pos_of_pos (show 0 < s + (n:ℝ)/2 by positivity)
  have h₂ := Real.Gamma_pos_of_pos (sub_pos.mpr hs.2)
  unfold constant
  positivity

def Q (Ω : Set (Space n)) := (Ω ×ˢ univ) ∪ (univ ×ˢ Ω)

abbrev pairs (n : ℕ) : Measure (Space n × Space n) := volume.prod volume

def jump (u : Space n → ℝ) (z : Space n × Space n) := u z.1 - u z.2

def denominator (s : ℝ) (z : Space n × Space n) := ‖z.1 - z.2‖ ^ ((n:ℝ) + 2*s)

def density (s : ℝ) (u v : Space n → ℝ) (z : Space n × Space n) :=
  jump u z * jump v z / denominator s z

def form (Ω : Set (Space n)) (s : ℝ) (u v : Space n → ℝ) :=
  constant n s / 2 * ∫ z in Q Ω, density s u v z ∂pairs n

def energyNorm (Ω : Set (Space n)) (s : ℝ) (u : Space n → ℝ) :=
  Real.sqrt (form Ω s u u)

/-- Zero-extension fractional Sobolev space, §§2.1–2.2. -/
structure InV (Ω : Set (Space n)) (s : ℝ) (u : Space n → ℝ) : Prop where
  square : MemLp u 2 volume
  exterior : ∀ᵐ x ∂volume, x ∉ Ω → u x = 0
  seminorm : Integrable (density s u u) (pairs n)

lemma denominator_nonneg (s : ℝ) (z : Space n × Space n) :
    0 ≤ denominator s z := Real.rpow_nonneg (norm_nonneg _) _

lemma density_nonneg (s : ℝ) (u : Space n → ℝ) (z : Space n × Space n) :
    0 ≤ density s u u z :=
  div_nonneg (mul_self_nonneg _) (denominator_nonneg _ _)

lemma InV.jump_measurable (hu : InV Ω s u) :
    AEMeasurable (jump u) (pairs n) :=
  (hu.square.aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).aemeasurable.sub
      (hu.square.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).aemeasurable

lemma InV.mixed (hu : InV Ω s u) (hv : InV Ω s v) :
    Integrable (density s u v) (pairs n) := by
  have hm : Measurable (denominator (n := n) s) :=
    ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
  apply (hu.seminorm.add hv.seminorm).mono'
  · exact ((hu.jump_measurable.mul hv.jump_measurable).div hm.aemeasurable).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, Pi.add_apply]
  unfold density
  rw [abs_div, abs_of_nonneg (denominator_nonneg s z), ← add_div]
  apply div_le_div_of_nonneg_right _ (denominator_nonneg s z)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (jump u z - jump v z), sq_nonneg (jump u z + jump v z)]

lemma density_sub_left (s : ℝ) (u v w : Space n → ℝ) :
    density s (u - v) w = density s u w - density s v w := by
  funext z
  simp only [density, jump, Pi.sub_apply]
  ring

lemma density_swap (s : ℝ) (u v : Space n → ℝ) :
    density s u v = density s v u := by
  funext z
  exact congrArg (fun a => a / denominator s z) (mul_comm (jump u z) (jump v z))

lemma InV.sub (hu : InV Ω s u) (hv : InV Ω s v) : InV Ω s (u - v) := by
  refine ⟨hu.square.sub hv.square,?_,?_⟩
  · filter_upwards [hu.exterior,hv.exterior] with x hx hy
    intro h
    simp [hx h,hy h]
  · rw [density_sub_left, density_swap s u, density_swap s v,
      density_sub_left, density_sub_left]
    exact (hu.seminorm.sub (hv.mixed hu)).sub ((hu.mixed hv).sub hv.seminorm)

lemma form_symm (Ω : Set (Space n)) (s : ℝ) (u v : Space n → ℝ) :
    form Ω s u v = form Ω s v u := by
  unfold form
  rw [density_swap s u v]

lemma form_sub_left (hu : InV Ω s u) (hv : InV Ω s v) (hw : InV Ω s w) :
    form Ω s (u-v) w = form Ω s u w - form Ω s v w := by
  unfold form
  rw [density_sub_left, ← mul_sub]
  exact congrArg (fun a => constant n s / 2 * a)
    (integral_sub ((hu.mixed hw).integrableOn (s := Q Ω))
      ((hv.mixed hw).integrableOn (s := Q Ω)))

lemma form_nonneg (Ω : Set (Space n)) (hs : s ∈ Ioo (0:ℝ) 1) (u : Space n → ℝ) :
    0 ≤ form Ω s u u :=
  mul_nonneg (half_pos (constant_pos n hs)).le (integral_nonneg (density_nonneg _ _))

theorem energy_sq (Ω : Set (Space n)) (hs : s ∈ Ioo (0:ℝ) 1) (u : Space n → ℝ) :
    energyNorm Ω s u ^ 2 = form Ω s u u :=
  Real.sq_sqrt (form_nonneg Ω hs u)

#print axioms InV.sub
#print axioms form_sub_left
#print axioms energy_sq

end NonLocalLib.Application.N15.Fractional
