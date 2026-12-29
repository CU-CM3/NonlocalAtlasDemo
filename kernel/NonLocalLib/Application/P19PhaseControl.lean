module
public import NonLocalLib.Application.P19PhaseBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Uniform total energy without differentiating the balance law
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

theorem uniform_control (hb : Bornology.IsBounded U) (hT : 0 ≤ T)
    (hr : ∀ n, 0 ≤ l n)
    (hL : ContinuousOn L (Icc 0 T)) (hd : ContinuousOn dL (Icc 0 T))
    (he : ∀ n, Balance (X n) (V n) (s n) L dL T (δ n) (l n) μ γ)
    (hi : ∀ n, (s n 0).energy (δ n) (l n) μ γ ≤ B)
    (hk : ∀ n, ‖V n 0‖^2/2 ≤ C) (hM : 0 ≤ M)
    (hx : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ n, ∀ t ∈ Icc 0 T,
      (s n t).energy (δ n) (l n) μ γ + ‖V n t‖ ^ 2 / 2 ≤ R := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hbound := fun n t ht => Lp.norm_le_of_ae_bound (f := X n t) hM (hx n t ht)
  exact integrated_bound (P := fun n t => (s n t).energy (δ n) (l n) μ γ)
    hT (by positivity) hL hd hbound hi hk (fun n => (he n).upper (hr n))

theorem common_subsequence (hU : IsOpen U) (hμ : 0 < μ) (hγ : 0 < γ)
    (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hb : Bornology.IsBounded U) (hT : 0 ≤ T)
    (hr : ∀ n, 0 ≤ l n)
    (hL : ContinuousOn L (Icc 0 T)) (hd : ContinuousOn dL (Icc 0 T))
    (he : ∀ n, Balance (X n) (V n) (s n) L dL T (δ n) (l n) μ γ)
    (hi : ∀ n, (s n 0).energy (δ n) (l n) μ γ ≤ B)
    (hk : ∀ n, ‖V n 0‖^2/2 ≤ C) (hM : 0 ≤ M)
    (hx : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ (u : ℝ → SliceField U ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn u (Icc 0 T) ∧
      TendstoUniformlyOn (X ∘ φ) u atTop (Icc 0 T) := by
  obtain ⟨R,hR,h⟩ := uniform_control hb hT hr hL hd he hi hk hM hx
  refine kinetic_compact (fun n => (he n).velocity) hR.le ?_ ?_
  · intro n t ht'
    exact (le_add_of_nonneg_left
      ((s n t).energy_nonneg (hp n) (hr n) hμ hγ)).trans (h n t ht')
  intro t h₁
  exact compact_states hU hb hp ht hr hμ hγ (fun n => s n t) hR.le
    (fun n => (le_add_of_nonneg_right (by positivity)).trans (h n t h₁))
    hM (fun n => hx n t h₁)

#print axioms uniform_control
#print axioms common_subsequence

end NonLocalLib.Application.P19.Phase
