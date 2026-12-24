module

public import NonLocalLib.Kernel.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The integral Cauchy problem for bounded generators

Observables, restrictions and conserved quantities for continuous trajectories
on the closed half-line. The integral equation itself does not presuppose a
classical time derivative.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Semigroup
open Set LinearEvolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def evolve (A : E →L[ℝ] E) (x : E) (t : ℝ) := prop A t x

def Mild (A : E →L[ℝ] E) (x : E) (u : ℝ → E) : Prop :=
  ContinuousOn u (Ici 0) ∧ ∀ t, 0 ≤ t → u t = x + ∫ s in (0 : ℝ)..t, A (u s)

variable {A : E →L[ℝ] E} {x : E} {u : ℝ → E}

theorem derivative (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (evolve A x) (A (evolve A x t)) t := by
  have h := (prop_deriv A t).clm_apply (hasDerivAt_const t x)
  rw [map_zero, add_zero] at h
  exact h

omit [CompleteSpace E] in
@[simp] theorem initial (A : E →L[ℝ] E) (x : E) : evolve A x 0 = x :=
  prop_zero A x

theorem evolves (A : E →L[ℝ] E) (x : E) : Mild A x (evolve A x) := by
  have hc : Continuous (evolve A x) :=
    continuous_iff_continuousAt.mpr fun t => (derivative A x t).continuousAt
  refine ⟨hc.continuousOn, fun t _ => ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := evolve A x) (f' := fun s => A (evolve A x s)) (a := (0 : ℝ)) (b := t)
    (fun s _ => derivative A x s) ((A.continuous.comp hc).intervalIntegrable 0 t)
  rw [h, initial, add_comm, sub_add_cancel]

theorem Mild.unique (h : Mild A x u) : EqOn u (evolve A x) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  let b := fun s : ℝ => A (u (max 0 s))
  have hc : Continuous b := A.continuous.comp
    (h.1.comp_continuous (continuous_const.max continuous_id) (fun _ => le_max_left _ _))
  let z := fun s : ℝ => x + ∫ r in (0 : ℝ)..s, b r
  have he : EqOn u z (Icc 0 t) := by
    intro s hs
    rw [h.2 s hs.1]
    unfold z
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro r hr
    simp only [b, max_eq_right hr.1]
  have hu : Solves A (fun _ => 0) x t u := by
    refine ⟨by simpa using h.2 0 le_rfl, fun s hs => ?_⟩
    have hd : HasDerivAt z (b s) s :=
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0 : ℝ) s)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add x
    rw [add_zero, show A (u s) = b s by simp only [b, max_eq_right hs.1]]
    exact hd.hasDerivWithinAt.congr (fun _ hr => he hr) (he hs)
  have eq := hu.eq_response continuousOn_const (show t ∈ Icc 0 t from ⟨ht', le_rfl⟩)
  simpa [response, evolve] using eq

theorem intertwine (A : E →L[ℝ] E) (B : F →L[ℝ] F) (T : E →L[ℝ] F)
    (h : ∀ y, T (A y) = B (T y)) (x : E) :
    EqOn (fun t => T (evolve A x t)) (evolve B (T x)) (Ici 0) := by
  apply Mild.unique
  have hc : Continuous (evolve A x) :=
    continuous_iff_continuousAt.mpr fun t => (derivative A x t).continuousAt
  refine ⟨(T.continuous.comp hc).continuousOn, fun t ht => ?_⟩
  dsimp only
  have hi : IntervalIntegrable (fun s => A (evolve A x s)) MeasureTheory.volume 0 t :=
    (A.continuous.comp hc).intervalIntegrable 0 t
  rw [(evolves A x).2 t ht, map_add, ← T.intervalIntegral_comp_comm hi]
  simp only [h]

theorem conserved (A : E →L[ℝ] E) (T : E →L[ℝ] F)
    (h : ∀ y, T (A y) = 0) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    T (evolve A x t) = T x := by
  have he := intertwine A 0 T h x (show t ∈ Ici 0 from ht)
  simpa [evolve, prop] using he

end NonLocalLib.Kernel.Semigroup
