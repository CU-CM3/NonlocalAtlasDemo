module
public import NonLocalLib.Application.P19PhaseCoefficient
public import NonLocalLib.Application.P18AntiplaneLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Recovering compactness of the displacements directly from (7.4)–(7.6)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}

theorem positive_moment : 0 < radialMass 2 unitWeight := by
  rw [unit_moment]
  positivity

theorem unit_bracket (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) : unitWeight t ∈ Icc (0:ℝ) 1 :=
  ⟨zero_le_one,le_rfl⟩

theorem State.probe (s : State U u) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : 0 < ε) (hr : 0 ≤ η) (hμ : 0 < μ) (hγ : 0 < γ) (hc : s.energy ε η μ γ ≤ C) :
    (transverse 2).potential U 1 unitWeight capped ε (zeroOutside u) ≤
      ENNReal.ofReal (coefficient μ γ * C * omega 2) := by
  obtain ⟨H,V⟩ := s.extension hU.measurableSet hb
  have hq := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one 0
  have hn : 0 ≤ coefficient μ γ := by unfold coefficient; positivity
  refine (H.probe V (k := 1) rfl hq he (s.range hU.measurableSet) U).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right ((s.diffuse_le hU.measurableSet hb he hr hμ hγ).trans
    (mul_le_mul_of_nonneg_left hc hn)) (omega_pos _).le

theorem compact_states (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {z : ℕ → SliceField U ℝ} {δ l : ℕ → ℝ}
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hr : ∀ n, 0 ≤ l n)
    (hμ : 0 < μ) (hγ : 0 < γ) (s : ∀ n, State U (z n)) (hC : 0 ≤ C)
    (hc : ∀ n, (s n).energy (δ n) (l n) μ γ ≤ C)
    (hM : 0 ≤ M) (hm : ∀ n, ∀ᵐ y ∂volume.restrict U, ‖z n y‖ ≤ M) :
    IsCompact (closure (range z)) := by
  have hn : 0 ≤ coefficient μ γ := by unfold coefficient; positivity
  exact spatial hU hb hM hm positive_moment measurable_const (fun _ _ => zero_le_one)
    capped_law (mul_nonneg (mul_nonneg hn hC) (omega_pos _).le) hd ht
      (fun n => (s n).probe hU hb (hd n) (hr n) hμ hγ (hc n))

#print axioms positive_moment
#print axioms unit_bracket
#print axioms State.probe
#print axioms compact_states

end NonLocalLib.Application.P19.Phase
