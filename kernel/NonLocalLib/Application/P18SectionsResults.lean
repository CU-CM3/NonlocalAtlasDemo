module

public import NonLocalLib.Application.P18SectionsEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Theorem 3.3, time integrals of fracture energy and crack length

R. Lipton, Journal of Elasticity 117 (2014), printed pp. 22–23,
27–28, 30, 32–33, PDF pp. 2–3, 7–8, 10, 12–13.
SHA256 8d8b14cf5342991a80bb183d6a2675a0ac07a844a677845dcd83e7594480dee7.

Displacements are represented in L² of the plane by zero extension.
With the limit motion and bound (3.2) as stated in Theorem 3.1,
equations (2.2)–(2.4) suffice to recover time measurability of both
costs. Positivity of the fracture coefficient follows using the
whole-neighborhood normalization immediately below (2.23), not from
nonnegativity of J alone. No construction of the limit in Theorem 3.1
or claim about the pointwise kinetic lower bound is made.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

variable {V : ℝ → Plane → Plane} {S : ℝ → Set Plane} {M : ℝ}

-- claim: P18-t3-3@1
/-- Both (3.8) and (3.9) on every initial subinterval, also as real
Lebesgue integrals. The input is the limit of Theorem 3.1. The proof
does not use the kinetic energy inequality of Theorem 3.2. -/
theorem fracture_integrals (P : Material) (hd : IsOpen D)
    (h : LimitMotion P D T M u V S) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫⁻ s in Icc 0 t, griffith P D (V s) (S s)) ≤ ENNReal.ofReal M * ENNReal.ofReal t ∧
    (∫⁻ s in Icc 0 t, griffith P D (V s) (S s)) < ⊤ ∧
    IntegrableOn (fun s => (griffith P D (V s) (S s)).toReal) (Icc 0 t) volume ∧
    (∫⁻ s in Icc 0 t, μH[1] (S s)) ≤
      ENNReal.ofReal M / ENNReal.ofReal (release P) * ENNReal.ofReal t ∧
    (∫⁻ s in Icc 0 t, μH[1] (S s)) < ⊤ ∧
    IntegrableOn (fun s => (μH[1] (S s)).toReal) (Icc 0 t) volume := by
  have ht' := ht.1.trans ht.2
  have hg := meas_on (measurable_bulk h.time ht' h.gradient) ht.2
  have hl := meas_on (measurable_length h.time ht' hd h.traces) ht.2
  have he : AEMeasurable (fun s => griffith P D (V s) (S s)) (volume.restrict (Icc 0 t)) :=
    (aemeasurable_const.mul hg).add (aemeasurable_const.mul hl)
  obtain ⟨h₁,h₂,h₃⟩ := finite_time (ENNReal.ofReal_lt_top (r := M)) he
    (fun s hs => h.bound s (Icc_subset_Icc_right ht.2 hs))
  have hp := (ENNReal.ofReal_pos.mpr (release_pos P)).ne'
  refine ⟨h₁,h₂,h₃,finite_time (ENNReal.div_lt_top ENNReal.ofReal_ne_top hp) hl ?_⟩
  intro s hs
  rw [ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl ENNReal.ofReal_ne_top),mul_comm]
  exact le_trans (le_add_self)
    (h.bound s (Icc_subset_Icc_right ht.2 hs))

#print axioms fracture_integrals

end NonLocalLib.Application.P18.Sections
