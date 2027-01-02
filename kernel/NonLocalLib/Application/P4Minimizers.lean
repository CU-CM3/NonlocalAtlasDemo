module

public import NonLocalLib.Application.P4Data

/-!
# P4 — constrained minima and equations with the dual bounds

The prescribed data enter through a lift on the body. In the free problem
solvability is equivalent to force and torque balance, and the norm
of the canonical solution equals the norm of the induced load.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

open Kernel.DualWork

/-- Pure prescribed displacement. The solution is unique in the affine
class, hence also the unique minimizer of (11) there. -/
def FixedLaw (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) : Prop :=
  ∀ I : Set V, ∀ hi : I ⊆ s, MeasurableSet I → (interior I).Nonempty →
  ∀ b : V → V, (∀ v : Fields s, fixedOn I v → testable (s \ I) b v) →
    BddAbove (ratios (fixedSpace hi) (size18 w κ η) (loadOn (s \ I) b)) →
    (∀ y : Fields s,
      (FixedMinimum w κ η I b y ↔ negativeL s w κ η y =ᵐ[dom (s \ I)] b) ∧
      ((∀ v : Fields s, fixedOn I v → work18 w κ η y v = loadOn (s \ I) b v) ↔
        negativeL s w κ η y =ᵐ[dom (s \ I)] b)) ∧
    ∀ h : Fields s, ∃ u : Fields s,
      (u : V → V) =ᵐ[dom I] (h : V → V) ∧ negativeL s w κ η u =ᵐ[dom (s \ I)] b ∧
      (∀ y : Fields s, (y : V → V) =ᵐ[dom I] (h : V → V) →
        negativeL s w κ η y =ᵐ[dom (s \ I)] b → y = u) ∧
      norm18 s w κ η u ≤ dual (fixedSpace hi) (size18 w κ η) (loadOn (s \ I) b) +
        volumeTrace w κ η I h

theorem fixed_law (H : Coefficients s w κ η) (hs : IsConnected s) :
    FixedLaw s w κ η := by
  intro I hi hm ho b ht hf
  let F := bodyLinear hi hm ht
  let m := dual (fixedSpace hi) (size18 w κ η) F
  have hc := dual_controls H hs.nonempty F (fixed_lower H hs hi ho) hf
  refine ⟨fun y => ⟨fixed_minimum_iff H hs.nonempty hi hm y ht,
    displacement_iff H hs.nonempty hi hm y ht⟩,?_⟩
  intro h
  obtain ⟨_,u,hu,eq,unique,bound,_⟩ := prescribed_displacement H hs I hi ho b m
    (nonneg hf) ht (fun v hv => hc v ((fixed_mem hi v).mpr hv)) h
  exact ⟨u,hu,(displacement_iff H hs.nonempty hi hm u ht).mp eq,
    fun y hy e => unique y hy ((displacement_iff H hs.nonempty hi hm y ht).mpr e),bound⟩

/-- Both volume equations of (16b), with no choice of gauge. -/
def FreeEquation (w : V → V → ℝ) (κ η : V → ℝ) (I : Set V) (b g : V → V) (u : Fields s) :=
  negativeL s w κ η u =ᵐ[dom (s \ I)] b ∧ negativeL s w κ η u =ᵐ[dom I] g

/-- Pure traction. The test space for the norm is the canonical section
of the quotient. All displacement fields are tested in the equation. -/
def FreeLaw (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (hb : Bornology.IsBounded s) : Prop :=
  ∀ I : Set V, MeasurableSet I → ∀ b g : V → V, FreeData s I b g →
    BddAbove (ratios (balanced hb) (size18 w κ η) (freeLoad I b g)) →
    (∀ y : Fields s, (FreeMinimum w κ η I b g y ↔ FreeEquation w κ η I b g y) ∧
      ((∀ v, work18 w κ η y v = freeLoad I b g v) ↔ FreeEquation w κ η I b g y)) ∧
    ((∃ y : Fields s, FreeEquation w κ η I b g y) ↔ compatible s I b g) ∧
    (compatible s I b g → ∃ u : Fields s,
      gauged s u ∧ FreeEquation w κ η I b g u ∧
      (∀ y : Fields s, gauged s y → FreeEquation w κ η I b g y → y = u) ∧
      (∀ y : Fields s, FreeEquation w κ η I b g y ↔ ∃ a, y = u + rigidMap hb a) ∧
      norm18 s w κ η u = dual (balanced hb) (size18 w κ η) (freeLoad I b g))

theorem free_law (H : Coefficients s w κ η) (hs : IsConnected s) :
    FreeLaw s w κ η H.rows.bounded := by
  intro I hm b g d hf
  let W := balanced H.rows.bounded
  let m := dual W (size18 w κ η) (freeLoad I b g)
  have hc := dual_controls H hs.nonempty d.linear (balanced_lower H hs) hf
  have eq (y : Fields s) : (∀ v, work18 w κ η y v = freeLoad I b g v) ↔
      FreeEquation w κ η I b g y := traction_iff H hs.nonempty d hm y
  have solve := fun h => (prescribed_traction H hs I b g d h m (nonneg hf)
    (fun v hv => hc v ((balanced_gauge _ v).mpr hv))).2
  refine ⟨fun y => ⟨free_minimum_iff H hs.nonempty d hm y,eq y⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨y,hy⟩
    exact necessary_balance H hs d ((eq y).mpr hy)
  · intro h
    obtain ⟨u,_,sol,_⟩ := solve h
    exact ⟨u,(eq u).mp sol⟩
  intro h
  obtain ⟨u,hu,sol,unique,orbit,_⟩ := solve h
  refine ⟨u,hu,(eq u).mp sol,fun y hy he => unique y hy ((eq y).mpr he),
    fun y => (eq y).symm.trans (orbit y),?_⟩
  exact (dual_identity H hs.nonempty ((balanced_gauge _ u).mpr hu)
    (fun v _ => sol v)).symm

#print axioms fixed_law
#print axioms free_law

end NonLocalLib.Application.P4.Body
