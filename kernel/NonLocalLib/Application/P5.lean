module

public import NonLocalLib.Kernel.BoundedJumps
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# P5 · The Hilbert space of projected bond energy

Mengesha and Du, archived author manuscript, §2.2. The coefficient
includes the square root of the kernel. The graph construction uses
Lebesgue measure restricted to the domain at both endpoints.
-/

@[expose] public section

open Set MeasureTheory NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory
open NonLocalLib.Kernel.Interaction
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.P5

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev fieldMeasure {d : ℕ} (Ω : Set (V d)) := (volume : Measure (V d)).restrict Ω

variable {d : ℕ}

def radial (ρ : ℝ → ℝ) (x y : V d) := ρ ‖y - x‖

def projection (p : V d × V d) := axis (p.1 - p.2)

def bondCoefficient (ρ : ℝ → ℝ) : V d × V d → V d :=
  coefficient (radial ρ) projection

abbrev EnergySpace (Ω : Set (V d)) (ρ : ℝ → ℝ) :=
  graph (fieldMeasure Ω) (bondCoefficient ρ)

-- claim: P5-result-2@1
/-- Theorem 2.1 and (2.2), archived manuscript pp. 4–5. Construct a
closed Hilbert subspace representing exactly the L² fields with a
square-integrable weighted projected jump. Each admissible field has a
unique graph representative, and the squared graph norm is the L² norm
squared plus bond energy. Assumes a nonnegative radial coefficient.
No local kernel integrability or constrained-space density is required. -/
theorem hilbertGraph (Ω : Set (V d)) (ρ : ℝ → ℝ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r) :
    IsClosed (EnergySpace Ω ρ : Set (Ambient (fieldMeasure Ω) (V d))) ∧
    CompleteSpace (EnergySpace Ω ρ) ∧
    (∀ u : Lp (V d) 2 (fieldMeasure Ω),
      MemLp (jump (bondCoefficient ρ) u) 2 ((fieldMeasure Ω).prod (fieldMeasure Ω)) ↔
        ∃! q : Lp ℝ 2 ((fieldMeasure Ω).prod (fieldMeasure Ω)),
          WithLp.toLp 2 (u,q) ∈ EnergySpace Ω ρ) ∧
    ∀ z : EnergySpace Ω ρ, ‖z‖ ^ 2 = ‖z.val.fst‖ ^ 2 +
      ∫ p : V d × V d, ρ ‖p.2 - p.1‖ * ⟪z.val.fst p.1 - z.val.fst p.2, projection p⟫ ^ 2
        ∂(fieldMeasure Ω).prod (fieldMeasure Ω) := by
  refine ⟨graph_closed _ _, inferInstance, fun u => field_iff _ u, fun z => ?_⟩
  rw [graph_norm]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun p =>
    square_jump (w := radial ρ) (e := projection) (fun _ _ => hp _ (norm_nonneg _)) z.val.fst p)

#print axioms hilbertGraph

-- claim: P5-result-4@1
/-- Lemma 2.7, archived manuscript pp. 8–9. Every displacement in L²
belongs to the projected-jump domain. Its energy is bounded above by
four times the radial mass times its squared L² norm. Assumes a measurable
nonnegative profile with integrable radial extension, taking the
consequence of compact support and (2.3) directly. The lower bound on
the constrained space requires a separate Poincaré estimate. -/
theorem integrableKernel (Ω : Set (V d)) (ρ : ℝ → ℝ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : Measurable ρ) (hi : Integrable (fun z : V d => ρ ‖z‖) volume)
    (u : Lp (V d) 2 (fieldMeasure Ω)) :
    MemLp (jump (bondCoefficient ρ) u) 2 ((fieldMeasure Ω).prod (fieldMeasure Ω)) ∧
    (∫ p, jump (bondCoefficient ρ) u p ^ 2 ∂(fieldMeasure Ω).prod (fieldMeasure Ω)) ≤
      4 * (∫ z : V d, ρ ‖z‖) * ‖u‖ ^ 2 := by
  have hw : StronglyMeasurable (Function.uncurry (radial ρ (d := d))) :=
    (hm.comp (measurable_snd.sub measurable_fst).norm).stronglyMeasurable
  have hs (x y : V d) : radial ρ y x = radial ρ x y := by
    rw [radial, radial, norm_sub_rev]
  have hrow (x : V d) : Integrable (radial ρ x) (fieldMeasure Ω) :=
    (hi.comp_sub_right x).integrableOn
  have hmass (x : V d) : net (fieldMeasure Ω) (radial ρ) x ≤ ∫ z : V d, ρ ‖z‖ := by
    refine (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun y => hp ‖y - x‖ (norm_nonneg _))) (hi.comp_sub_right x)).trans_eq ?_
    exact integral_sub_right_eq_self (fun z : V d => ρ ‖z‖) x
  have he : StronglyMeasurable (projection (d := d)) :=
    ((measurable_fst.sub measurable_snd).norm.inv.smul
      (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact full_domain hw hs (fun _ _ => hp _ (norm_nonneg _)) hrow hmass he
    (fun p => axis_unit (p.1 - p.2)) u

#print axioms integrableKernel

end NonLocalLib.Application.P5
