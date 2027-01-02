module

public import NonLocalLib.Kernel.PositiveWork
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine equilibrium for a form coercive on the test space

A load may only be defined as a linear functional on virtual displacements.
The load bound is imposed in the energy seminorm of the ambient space.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PositiveWork

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear work on the test space, measured against the energy seminorm. -/
structure Load (W : Submodule ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (F : E → ℝ) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  add : ∀ x ∈ W, ∀ y ∈ W, F (x + y) = F x + F y
  scale : ∀ (t : ℝ), ∀ x ∈ W, F (t • x) = t * F x
  bound : ∀ x ∈ W, |F x| ≤ m * Real.sqrt (B x x)

variable {W : Submodule ℝ E} {B : E →L[ℝ] E →L[ℝ] ℝ} {F : E → ℝ} {m : ℝ}

/-- Continuous realization on the subspace. No extension of the load is required. -/
def Load.dual (h : Load W B F m) (C : ℝ) (upper : ∀ x, Real.sqrt (B x x) ≤ C * ‖x‖) :
    StrongDual ℝ W := by
  let L : W →ₗ[ℝ] ℝ := {
    toFun := fun x => F x
    map_add' := fun x y => h.add x x.property y y.property
    map_smul' := fun t x => h.scale t x x.property }
  refine L.mkContinuous (m * C) (fun x => ?_)
  change ‖F x‖ ≤ m * C * ‖(x : E)‖
  rw [Real.norm_eq_abs, mul_assoc]
  exact (h.bound x x.property).trans (mul_le_mul_of_nonneg_left (upper x) h.nonneg)

/-- Squaring the Korn estimate suffices for Lax–Milgram on the subspace. -/
theorem restricted_coercive (B : E →L[ℝ] E →L[ℝ] ℝ) (W : Submodule ℝ E)
    (pos : ∀ x, 0 ≤ B x x) {c : ℝ} (hc : 0 < c)
    (lower : ∀ x ∈ W, c * ‖x‖ ≤ Real.sqrt (B x x)) :
    IsCoercive (B.bilinearComp W.subtypeL W.subtypeL) := by
  refine ⟨c ^ 2, by positivity, fun x => ?_⟩
  change c ^ 2 * ‖(x : E)‖ * ‖(x : E)‖ ≤ B x x
  have h := (Real.le_sqrt (mul_nonneg hc.le (norm_nonneg _)) (pos x)).mp
    (lower x x.property)
  rw [mul_pow] at h
  rw [mul_assoc, ← sq]
  exact h

/-- Existence and uniqueness in the prescribed affine class. -/
theorem affine_unique [CompleteSpace W] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (coercive : IsCoercive (B.bilinearComp W.subtypeL W.subtypeL))
    (C : ℝ) (upper : ∀ x, Real.sqrt (B x x) ≤ C * ‖x‖) (h : Load W B F m) (g : E) :
    ∃! u : E, u - g ∈ W ∧ ∀ v ∈ W, B u v = F v := by
  let A := B.bilinearComp W.subtypeL W.subtypeL
  let f := h.dual C upper - (B g).comp W.subtypeL
  obtain ⟨z, hz, unique⟩ := Variational.existsUnique A coercive f
  have hz' (v : W) : B z v = F v - B g v := hz v
  refine ⟨(z : E) + g, ⟨by simp, ?_⟩, ?_⟩
  · intro v hv
    rw [map_add]
    change B z v + B g v = F v
    exact (eq_sub_iff_add_eq.mp (hz' ⟨v, hv⟩))
  rintro u ⟨hu, sol⟩
  let x : W := ⟨u - g, hu⟩
  have he : x = z := by
    apply unique
    intro v
    change B (u - g) v = F v - B g v
    rw [map_sub]
    change B u v - B g v = _
    rw [sol v v.property]
  rw [← he]
  exact (sub_add_cancel u g).symm

/-- Bound by the dual norm and the best extension energy. -/
theorem trace_bound (symm : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (h : Load W B F m) (u g : E) (hu : u - g ∈ W)
    (sol : ∀ v ∈ W, B u v = F v) :
    Real.sqrt (B u u) ≤ m + sInf {r | ∃ d : E, d - g ∈ W ∧ r = Real.sqrt (B d d)} := by
  rw [add_comm, ← sub_le_iff_le_add]
  refine le_csInf ⟨_, g, by simp, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  have hdiff : u - d ∈ W := by simpa using W.sub_mem hu hd
  have work : B u (u - d) ≤ m * Real.sqrt (B (u - d) (u - d)) :=
    (sol _ hdiff).le.trans ((le_abs_self _).trans (h.bound _ hdiff))
  have est := lift_estimate B symm pos u d m work
  rw [sub_le_iff_le_add]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) h.nonneg, ?_⟩
  rw [add_sq, Real.sq_sqrt (pos d)]
  linarith only [est, mul_nonneg (Real.sqrt_nonneg (B d d)) h.nonneg]

/-- Potential with external work measured from an arbitrary reference lift.
Only values of F on the admissible differences are used. -/
def energyAt (B : E →L[ℝ] E →L[ℝ] ℝ) (F : E → ℝ) (g u : E) :=
  B u u / 2 - F (u - g)

theorem energy_line (symm : ∀ x y, B x y = B y x)
    (h : Load W B F m) {g u v : E} (hu : u - g ∈ W) (hv : v ∈ W) (t : ℝ) :
    energyAt B F g (u + t • v) =
      energyAt B F g u + t * (B u v - F v) + t ^ 2 * (B v v / 2) := by
  unfold energyAt
  rw [add_sub_right_comm, h.add _ hu _ (W.smul_mem t hv), h.scale _ _ hv]
  simp [symm v u]
  ring

/-- The signed virtual work is the derivative of the full potential. -/
theorem first_variation (symm : ∀ x y, B x y = B y x)
    (h : Load W B F m) {g u v : E} (hu : u - g ∈ W) (hv : v ∈ W) :
    HasDerivAt (fun t : ℝ => energyAt B F g (u + t • v)) (B u v - F v) 0 := by
  simp_rw [energy_line symm h hu hv]
  have d := (((hasDerivAt_id' (0 : ℝ)).mul_const (B u v - F v)).const_add
    (energyAt B F g u)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (B v v / 2))
  simpa [Pi.add_def] using d

/-- Exact excess energy for any competitor with the same trace. -/
theorem excess (symm : ∀ x y, B x y = B y x) (h : Load W B F m)
    {g u v : E} (hu : u - g ∈ W) (hv : v - g ∈ W)
    (sol : ∀ z ∈ W, B u z = F z) :
    energyAt B F g v = energyAt B F g u + B (v - u) (v - u) / 2 := by
  have hd : v - u ∈ W := by simpa using W.sub_mem hv hu
  have eq := energy_line symm h hu hd 1
  simpa [sol _ hd] using eq

#print axioms energy_line
#print axioms first_variation
#print axioms excess
#print axioms restricted_coercive
#print axioms affine_unique
#print axioms trace_bound

end NonLocalLib.Kernel.PositiveWork
