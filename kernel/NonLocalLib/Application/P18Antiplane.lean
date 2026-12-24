module

public import NonLocalLib.Application.P18P19Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P18P19.BondFlow
open scoped NNReal RealInnerProductSpace

/-!
# P18 · The scalar antiplane dynamics in physical bond coordinates

With z = εξ, (1.1) and (1.5) give the density ε⁻³ J(|z|/ε) and
the scalar energy profile r ↦ f(r²). The bond extension r is the
difference divided by sqrt(|z|). The zero exterior constraint is
imposed before either endpoint is evaluated. The gradient is the
first variation of the body-based bond integral.
-/

namespace NonLocalLib.Application.P18.Antiplane

open NonLocalLib.Kernel.Trajectory

def radial (k : Radial) : Radial :=
  { k with factor := (k.ε ^ 3)⁻¹, scale := by have := k.radius; positivity }

def bonds (k : Radial) : Interaction Plane ℝ where
  m := (radial k).measure Plane
  sfinite := (radial k).sfinite Plane
  finite := (radial k).moment Plane (by simp [Plane])
  e := fun _ => 1
  direction := measurable_const
  unit := by intro; simp

variable {D : Set Plane} (hD : MeasurableSet D) (k : Radial) (p : Profile)
    {T ρ : ℝ} {b db u v : ℝ → Field D} {u₀ v₀ : Field D}

def potential (u : Field D) : ℝ :=
  ∫ q, p.value ((bonds k).strain u q) ∂(bonds k).measure D

def gradient : Field D → Field D := p.gradient ((bonds k).operator hD D)

theorem pairing (u v : Field D) :
    ⟪gradient hD k p u, v⟫ =
      ∫ q, p.d ((bonds k).strain u q) * (bonds k).strain v q ∂(bonds k).measure D :=
  (bonds k).force hD D p u v

-- claim: P18-t2-1@2
/-- Repaired Theorem 2.1, (2.9), p. 28. A global Lipschitz bound
for the scalar force of the rescaled profile permits construction
on the whole time interval. The force includes a nonzero load. -/
theorem existence {K : ℝ≥0} (force : LipschitzWith K p.d)
    (hT : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T)) (ρ : ℝ) (_hρ : 0 < ρ) (u₀ v₀ : Field D) :
    WellPosed ρ T b (gradient hD k p) u₀ v₀ :=
  p.wellPosed ((bonds k).operator hD D) force ρ hT hb u₀ v₀

#print axioms existence

-- claim: P18-t2-2@1
/-- Theorem 2.2, (2.11)–(2.13), p. 28. For a classical trajectory
with the variational force, the work identity only needs the linear
growth of the scalar force. No global Lipschitz assumption enters. -/
theorem balance (hρ : 0 < ρ)
    (sol : Classical ρ T b (gradient hD k p) u₀ v₀ u v)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    potential k p (u t) + ρ / 2 * ‖v t‖ ^ 2 - ⟪b t, u t⟫ =
      (potential k p u₀ + ρ / 2 * ‖v₀‖ ^ 2 - ⟪b 0, u₀⟫) -
        ∫ r in (0 : ℝ)..t, ⟪db r, u r⟫ := by
  have h := (p.trajectory ((bonds k).operator hD D) hρ sol).work_balance hb hd ht
  unfold total at h
  rw [sol.1, sol.2.1, (bonds k).energy hD D p (u t), (bonds k).energy hD D p u₀] at h
  exact h

#print axioms balance

end NonLocalLib.Application.P18.Antiplane

end
