module

public import NonLocalLib.Application.P20Stored
public import NonLocalLib.Application.P20Comparison
public import NonLocalLib.Application.P20Energy
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P20.State

/-!
# P20 · Stability of the center-sampled dynamics

Use the actual pair and volumetric potentials, and the sampled force
sum. The full-cell convention in the norm estimate is made explicit.
No bound on reconstructed forces or energy derivatives is assumed.
-/

variable {d : ℕ} {k : Hydro d} {T t : ℝ} {D : Set (Space d)}

structure Evolution (k : Hydro d) (D : Set (Space d)) (T : ℝ) where
  u : ℝ → P20.Field D
  v : ℝ → P20.Field D
  a : ℝ → P20.Field D
  b : ℝ → P20.Field D
  node : Space d → Space d
  w : ℝ → Space d → Space d
  sub : k.ε ≤ 1
  dom : MeasurableSet D
  mesh : Measurable node
  rep : ∀ r ∈ Icc 0 T, Representative (u r) (w r)
  grid : ∀ r ∈ Icc 0 T, Grid node (w r)
  du : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (v s) (Icc 0 T) s
  dv : ∀ s ∈ Icc 0 T, HasDerivWithinAt v (a s) (Icc 0 T) s
  ca : ContinuousOn a (Icc 0 T)
  cb : ContinuousOn b (Icc 0 T)
  motion : ∀ s ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict D,
    a s x - b s x = k.response (w s) (node x)

variable [IsFiniteMeasure (volume.restrict D)] (P : Hydro.Storage k)
    (S : Evolution k D T)

def convexConstant (k : Hydro d) (D : Set (Space d)) (M : ℝ) :=
  2 * (k.tensile D + k.hydro D M)

def first (k : Hydro d) (D : Set (Space d)) := 2 * k.tensile D

def second (k : Hydro d) := 2*k.loadFactor

theorem boundedCase (ht : t ∈ Icc 0 T)
    {M : ℝ} (p : 0 ≤ M) (g : ∀ z, |k.G z| ≤ M) :
    P.energy (S.u t) (S.v t) (S.w t) ≤
      (Real.sqrt (P.energy (S.u 0) (S.v 0) (S.w 0)) + t * convexConstant k D M / k.ε^2 +
        ∫ r in (0:ℝ)..t, ‖S.b r‖)^2 := by
  let A := (k.tensile D + k.hydro D M) / k.ε^2
  have h0 : 0 ∈ Icc (0:ℝ) T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have acc (s : ℝ) (h : s ∈ Icc 0 T) : ‖S.a s-S.b s‖ ≤ A + 0*‖S.u s‖ := by
    rw [zero_mul,add_zero]
    have e := k.acceleration (S.motion s h) (k.limited p g S.node (S.w s))
    unfold A
    rw [add_div]
    exact e.trans (add_le_add (k.horizon S.sub) le_rfl)
  have growth (s : ℝ) (h : s ∈ Icc 0 T) :
      P.potential (S.u s) (S.w s) - P.potential (S.u 0) (S.w 0) ≤
        A*‖S.u s - S.u 0‖ + 0/2 * (‖S.u s‖ + ‖S.u 0‖) * ‖S.u s-S.u 0‖ := by
    simpa only [A,zero_div,zero_mul,add_zero] using
      P.limited S.dom S.sub (S.rep s h) (S.rep 0 h0) p g
  let H : Envelope (P20.Field D) T A 0 :=
    ⟨S.u,S.v,S.a,S.b,fun s => P.potential (S.u s) (S.w s),P.potential_pos _ _,
      div_nonneg (add_nonneg k.tensile_pos (k.hydro_pos p)) (sq_nonneg _),
      le_rfl,S.du,S.dv,S.ca,S.cb,acc,growth⟩
  rw [show t * convexConstant k D M / k.ε^2 = t*(2*A) by unfold convexConstant A; ring]
  exact H.bounded rfl ht

theorem quadraticCase (ht : t ∈ Icc 0 T)
    (g : ∀ z, P.g z = k.Lg/2*z^2) :
    P.augmented (S.u t) (S.v t) (S.w t) ≤
      Real.exp (3*(second k / k.ε^2 + 1)*t) *
        (P.augmented (S.u 0) (S.v 0) (S.w 0) + ∫ s in (0:ℝ)..T,
          ((first k D)^2/k.ε^4 + ‖S.b s‖^2) * Real.exp (-(3*(second k / k.ε^2 + 1)*s))) := by
  let A := k.tensile D / k.ε^2
  let B := k.loadFactor / k.ε^2
  have h0 : 0 ∈ Icc (0:ℝ) T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have acc (s : ℝ) (h : s ∈ Icc 0 T) : ‖S.a s-S.b s‖ ≤ A + B*‖S.u s‖ := by
    have w := S.rep s h
    have e := k.acceleration (S.motion s h) (k.volumeL2 w.meas S.mesh
      (w.samples S.dom (S.grid s h)))
    exact e.trans (add_le_add (k.horizon S.sub) le_rfl)
  let H : Envelope (P20.Field D) T A B :=
    ⟨S.u,S.v,S.a,S.b,fun s => P.potential (S.u s) (S.w s),P.potential_pos _ _,
      div_nonneg k.tensile_pos (sq_nonneg _),div_nonneg k.loadFactor_pos (sq_nonneg _),
      S.du,S.dv,S.ca,S.cb,acc,
      fun s h => P.quadratic S.dom S.sub (S.rep s h) (S.rep 0 h0) g⟩
  simp only [show second k / k.ε^2 = 2*B by unfold second B; ring,
    show (first k D)^2/k.ε^4 = (2*A)^2 by unfold first A; ring]
  exact H.quadratic ht

-- claim: P20-t2@2
/-- Theorem 2, (33)–(34), for the full-cell convention in (163).
The constants contain derivative bounds, interaction moments and body
volume. The estimates do not use a mesh size or the number of cells. -/
theorem stability (ht : t ∈ Icc 0 T) :
    (∀ M ≥ 0, (∀ z, |k.G z| ≤ M) →
      P.energy (S.u t) (S.v t) (S.w t) ≤
        (Real.sqrt (P.energy (S.u 0) (S.v 0) (S.w 0)) + t * convexConstant k D M / k.ε^2 +
          ∫ r in (0:ℝ)..t, ‖S.b r‖)^2) ∧
    ((∀ z, P.g z = k.Lg/2*z^2) →
      P.augmented (S.u t) (S.v t) (S.w t) ≤
        Real.exp (3*(second k / k.ε^2 + 1)*t) *
          (P.augmented (S.u 0) (S.v 0) (S.w 0) + ∫ s in (0:ℝ)..T,
            ((first k D)^2/k.ε^4 + ‖S.b s‖^2) * Real.exp (-(3*(second k / k.ε^2 + 1)*s)))) :=
  ⟨fun _ => boundedCase P S ht,quadraticCase P S ht⟩

#print axioms stability

end NonLocalLib.Application.P20.State
end
