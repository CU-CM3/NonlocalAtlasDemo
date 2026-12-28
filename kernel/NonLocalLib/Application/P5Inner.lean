module

public import NonLocalLib.Application.P5
public import NonLocalLib.Kernel.JumpBilinear

/-!
# P5 · Bilinear identification of the bond space

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Section 2.2, pp. 4–5. Directions are zero on the diagonal.
The formula is insensitive to simultaneously reversing both directions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

theorem projection_measurable : StronglyMeasurable (projection (d:=d)) :=
  ((measurable_fst.sub measurable_snd).norm.inv.smul
    (measurable_fst.sub measurable_snd)).stronglyMeasurable

abbrev squareDensity (ρ : ℝ → ℝ) (u : V d → V d) (p : V d × V d) :=
  ρ ‖p.2 - p.1‖ * ⟪u p.1 - u p.2, projection p⟫ ^ 2

-- claim: P5-result-2@1
/-- Theorem 2.1 and (2.2). The actual energy integral singles out exactly the
fields admitting a unique graph lift. Its inner product is the stated L²
pairing plus the iterated projected bond integral, including mixed terms.
Here the radial profile uses a measurable nonnegative representative. -/
theorem energy_inner (Ω : Set (V d)) (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r) :
    CompleteSpace (EnergySpace Ω ρ) ∧
    (∀ u : Lp (V d) 2 (fieldMeasure Ω),
      Integrable (squareDensity ρ u) ((fieldMeasure Ω).prod (fieldMeasure Ω)) ↔
      ∃! q : Lp ℝ 2 ((fieldMeasure Ω).prod (fieldMeasure Ω)),
        WithLp.toLp 2 (u,q) ∈ EnergySpace Ω ρ) ∧
    (∀ z v : EnergySpace Ω ρ,
      ⟪z,v⟫ = ⟪z.val.fst,v.val.fst⟫ +
        ∫ x, ∫ y, ρ ‖y-x‖ * ⟪z.val.fst x - z.val.fst y, projection (x,y)⟫ *
          ⟪v.val.fst x - v.val.fst y, projection (x,y)⟫ ∂fieldMeasure Ω ∂fieldMeasure Ω) ∧
    ∀ z : EnergySpace Ω ρ, ‖z‖ ^ 2 = ‖z.val.fst‖ ^ 2 +
      ∫ p, squareDensity ρ z.val.fst p ∂(fieldMeasure Ω).prod (fieldMeasure Ω) := by
  have hw : Measurable (Function.uncurry (radial ρ (d:=d))) :=
    hm.comp (measurable_snd.sub measurable_fst).norm
  have hn (x y : V d) : 0 ≤ radial ρ x y := hp _ (norm_nonneg _)
  exact ⟨inferInstance,energy_iff hw hn projection_measurable,
    graph_inner hn,(hilbertGraph Ω ρ hp).2.2.2⟩

#print axioms energy_inner

end NonLocalLib.Application.P5
