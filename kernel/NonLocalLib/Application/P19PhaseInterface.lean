module
public import NonLocalLib.Application.P19PhaseInitial
public import NonLocalLib.Application.P19SharpPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Sharp-interface subsequence with the hypotheses of Theorem 7.2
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

/-- On a singleton interval no kinetic data are needed for a spatial
compactness assertion. The zero derivative is valid on this interval. -/
theorem singleton_balance (X : ℝ → SliceField U ℝ) (s : ∀ t, State U (X t)) :
    Balance X (fun _ => 0) s L dL 0 ε η μ γ := by
  constructor
  · intro t ht
    have h : t = 0 := le_antisymm ht.2 ht.1
    subst t
    refine (hasDerivWithinAt_const 0 (Icc (0:ℝ) 0) (X 0)).congr_mono ?_ rfl Subset.rfl
    intro r hr
    rw [le_antisymm hr.2 hr.1]
  refine ⟨fun _ _ => 0,by simp,?_⟩
  intro t ht
  rw [le_antisymm ht.2 ht.1]
  simp

-- claim: P19-t7-2@1
/-- Theorem 7.2, pp. 185–186, (7.12)–(7.13), for the phase-field
evolutions with (7.10) and the minus sign in (7.11) as printed.
Only (a) and (b) are needed as uniform data. Even the velocity at zero
may depend on the sequence index. Its bound follows from the two weak
tests on a short time interval. This does not claim existence of the
input evolutions or apply the calculation to the opposite viscosity sign. -/
theorem phase_interface (hU : IsOpen U) (hμ : 0 < μ) (hγ : 0 < γ)
    (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hb : Bornology.IsBounded U) (hT : 0 ≤ T)
    (hr : ∀ n, 0 ≤ l n)
    (hL : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (dL t) (Icc 0 T) t)
    (hd : ContinuousOn dL (Icc 0 T))
    (he : ∀ n, WeakEvolution (X n) (V n) (s n) L dL T (δ n) (l n) μ γ)
    (hi : ∀ n, (s n 0).energy (δ n) (l n) μ γ ≤ B)
    (hM : 0 ≤ M)
    (hx : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ (y : ℝ → SliceField U ℝ) (φ : ℕ → ℕ) (D : ℝ), StrictMono φ ∧
      ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ φ) y atTop (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, griffithSlice U (y t) μ γ D := by
  rcases hT.eq_or_lt with h | h
  · subst T
    exact phase_fixed_velocity hU hμ hγ hp ht hb le_rfl hr hL hd
      (fun n => singleton_balance (X n) (s n)) hi 0 (fun _ => rfl) hM hx
  obtain ⟨C,hC⟩ := phase_initial_control hμ hγ hp hb h hr hL hd he hi hM hx
  exact phase_limit hU hμ hγ hp ht hb hT hr hL hd (fun n => (he n).toBalance)
    hi hC hM hx

#print axioms singleton_balance
#print axioms phase_interface

end NonLocalLib.Application.P19.Phase
