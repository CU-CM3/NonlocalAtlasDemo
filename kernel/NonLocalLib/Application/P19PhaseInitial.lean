module
public import NonLocalLib.Application.P19PhaseSign
public import NonLocalLib.Kernel.InitialFromTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Deriving a uniform initial kinetic bound even for varying velocities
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

/-- Consequences of the H²-in-time and spatial Sobolev regularity
on p. 186, the balance (7.10) and two tests of (7.11). The velocity
has its absolutely continuous L² representative. No uniform bound on
the acceleration or the initial velocity is included. -/
structure WeakEvolution (X V : ℝ → SliceField U ℝ) (s : ∀ t, State U (X t))
    (L dL : ℝ → SliceField U ℝ) (T ε η μ γ : ℝ) : Prop
    extends Balance X V s L dL T ε η μ γ where
  ac : AbsolutelyContinuousOnInterval V 0 T
  tests : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    ∃ (a : SliceField U ℝ) (Z : Body 2 → Body 2), HasDerivAt V a t ∧
      WeakTests (s t) η (V t) a (L t) Z

/-- Only the first min(T,μ/4) units of the motion are needed. -/
theorem phase_initial_control (hμ : 0 < μ) (hγ : 0 < γ) (hp : ∀ n, 0 < δ n)
    (hb : Bornology.IsBounded U) (hT : 0 < T) (hr : ∀ n, 0 ≤ l n)
    (hL : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (dL t) (Icc 0 T) t)
    (hd : ContinuousOn dL (Icc 0 T))
    (he : ∀ n, WeakEvolution (X n) (V n) (s n) L dL T (δ n) (l n) μ γ)
    (hi : ∀ n, (s n 0).energy (δ n) (l n) μ γ ≤ B) (hM : 0 ≤ M)
    (hx : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ C : ℝ, ∀ n, ‖V n 0‖^2/2 ≤ C := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let N := (↑(measureUnivNNReal (volume.restrict U)) : ℝ) ^
    (2 : ℝ≥0∞).toReal⁻¹ * M
  have hN (n) (t) (ht : t ∈ Icc 0 T) : ‖X n t‖ ≤ N :=
    Lp.norm_le_of_ae_bound hM (hx n t ht)
  have hc : ContinuousOn L (Icc 0 T) := fun t h => (hL t h).continuousWithinAt
  obtain ⟨b,hb'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨c,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  let R := (|b|+|c|) * N
  have hR : 0 ≤ R := by unfold R N; positivity
  have bound (n) (t) (ht : t ∈ Icc 0 T) :
      |⟪L t,X n t⟫| ≤ R ∧ |⟪dL t,X n t⟫| ≤ R := by
    have h (q : SliceField U ℝ) (hq : ‖q‖ ≤ |b|+|c|) : |⟪q,X n t⟫| ≤ R :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hq (hN n t ht)
        (norm_nonneg _) (by positivity))
    exact ⟨h _ (by linarith [hb' t ht,le_abs_self b,abs_nonneg c]),
      h _ (by linarith [hc' t ht,le_abs_self c,abs_nonneg b])⟩
  let h := min T (μ/4)
  have hpos : 0 < h := lt_min hT (by positivity)
  have hsmall : h*(2/μ) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hμ]
    linarith [show h ≤ μ/4 from min_le_right _ _]
  refine ⟨kineticCeiling h T (2/μ) R N (B+R*T),fun n => ?_⟩
  refine initial_from_tests (P := fun t => (s n t).energy (δ n) (l n) μ γ)
    hT.le (he n).velocity (he n).ac hL hd (bound n) ?_
    hpos (min_le_left _ _) (by positivity) hR hsmall
    (fun t _ => (s n t).energy_nonneg (hp n) (hr n) hμ hγ)
    (hi n) (hN n) ((he n).toBalance.upper (hr n))
  filter_upwards [(he n).tests] with t ht
  obtain ⟨a,Z,ha,hts⟩ := ht
  exact ⟨a,ha,hts.control (hp n) (hr n) hμ hγ⟩

#print axioms phase_initial_control

end NonLocalLib.Application.P19.Phase
