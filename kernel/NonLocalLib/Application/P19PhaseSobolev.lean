module
public import NonLocalLib.Application.P19PhaseInterface
public import NonLocalLib.Kernel.MotionPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Theorem 7.2 from the integral representatives of the Sobolev data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}
open NonLocalLib.Kernel.Trajectory
variable {X V : ℕ → ℝ → SliceField U ℝ} {Y L dL : ℝ → SliceField U ℝ}
    {δ l : ℕ → ℝ} {s : ∀ n t, State U (X n t)} {σ : ℕ → ℕ}

/-- Section 7 on an arbitrary fixed interval. Use the integral
representatives of the two time derivatives. The same Z occurs in
the work law and in both evaluations of (7.11), with no uniform
estimate built into this one-evolution predicate. -/
structure SobolevMotion (X V : ℝ → SliceField U ℝ) (s : ∀ t, State U (X t))
    (L dL : ℝ → SliceField U ℝ) (T ε η μ γ : ℝ) : Prop where
  position : ∀ t ∈ Icc 0 T, X t = X 0 + ∫ r in (0:ℝ)..t, V r
  acceleration : ∃ (A : ℝ → SliceField U ℝ) (Z : ℝ → Body 2 → Body 2),
    MemLp A 2 (volume.restrict (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, V t = V 0 + ∫ r in (0:ℝ)..t, A r) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), WeakTests (s t) η (V t) (A t) (L t) (Z t)) ∧
    IntervalIntegrable (fun r => damping (s r) η (Z r)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, (s t).energy ε η μ γ + ‖V t‖ ^ 2 / 2 - ⟪L t,X t⟫ =
      (s 0).energy ε η μ γ + ‖V 0‖ ^ 2 / 2 - ⟪L 0,X 0⟫ -
        (∫ r in (0:ℝ)..t, damping (s r) η (Z r)) - ∫ r in (0:ℝ)..t, ⟪dL r,X r⟫

theorem SobolevMotion.weak {x y : ℝ → SliceField U ℝ} {r : ∀ t, State U (x t)}
    (h : SobolevMotion x y r L dL T ε η μ γ) (hT : 0 ≤ T) :
    WeakEvolution x y r L dL T ε η μ γ := by
  obtain ⟨A,Z,hA,hy,hz,hi,he⟩ := h.acceleration
  have ha : IntervalIntegrable A volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact hA.integrable (by norm_num)
  obtain ⟨hv,hd⟩ := velocity_primitive hT ha hy
  refine ⟨⟨position_primitive hT hv h.position,Z,hi,he⟩,hv,?_⟩
  filter_upwards [hd,hz] with t ht ht'
  exact ⟨A t,Z t,ht,ht'⟩

-- claim: P19-t7-2@1
/-- From the actual time primitives and signed equations to (7.12)
and (7.13). Stability (7.9) can be dropped for this conclusion.
All orders of quantification in the two uniform hypotheses are kept. -/
theorem phase_sobolev (hU : IsOpen U) (hμ : 0 < μ) (hγ : 0 < γ)
    (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hb : Bornology.IsBounded U) (hT : 0 ≤ T)
    (hr : ∀ n, 0 ≤ l n)
    (hL : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (dL t) (Icc 0 T) t)
    (hd : ContinuousOn dL (Icc 0 T))
    (he : ∀ n, SobolevMotion (X n) (V n) (s n) L dL T (δ n) (l n) μ γ)
    (hi : ∀ n, (s n 0).energy (δ n) (l n) μ γ ≤ B)
    (hM : 0 ≤ M)
    (hx : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ (y : ℝ → SliceField U ℝ) (φ : ℕ → ℕ) (D : ℝ), StrictMono φ ∧
      ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ φ) y atTop (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, griffithSlice U (y t) μ γ D := by
  exact phase_interface hU hμ hγ hp ht hb hT hr hL hd (fun n => (he n).weak hT) hi hM hx

#print axioms SobolevMotion.weak
#print axioms phase_sobolev

end NonLocalLib.Application.P19.Phase
