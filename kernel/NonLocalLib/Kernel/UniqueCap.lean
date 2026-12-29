module
public import NonLocalLib.Kernel.OverlapCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compatibility of traces for different choices of the normal
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {b : F} {m y z : E} {a t : ℝ}

theorem capTrace.unique_nonopposite (hi : Integrable u volume)
    (hc : capTrace u x n c) (hb : capTrace u x m b)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hne : n ≠ -m) : c = b := by
  by_contra he
  have hd : 0 < ‖c-b‖ := norm_sub_pos_iff.mpr he
  have hv := unit_ball_positive E
  obtain ⟨δ,hδ,hov⟩ := overlap_cap hn hm hne x
  let a := δ^finrank ℝ E * volume.real (ball (0:E) 1) * ‖c-b‖ / 4
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨r,hr,h1,h2⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((hc.small ha).and (hb.small ha))).exists
  have hr' : 0 < r := hr
  obtain ⟨z,hx,hy⟩ := hov r hr'
  have h3 := (cap_le_both hi hx hy (mul_pos hδ hr')).trans (add_le_add h1 h2)
  have h4 : 4 * a * r^finrank ℝ E ≤ a * r^finrank ℝ E + a * r^finrank ℝ E :=
    (le_of_eq (by unfold a; rw [mul_pow]; ring)).trans h3
  linarith [mul_pos ha (pow_pos hr' (finrank ℝ E))]

theorem capTrace.unique_same (hi : Integrable u volume)
    (hc : capTrace u x n c) (hb : capTrace u x n b) (hn : ‖n‖ = 1) : c = b :=
  hc.unique_nonopposite hi hb hn hn (fun h => by
    have he := congrArg (fun s => ⟪n,s⟫) h
    simp [inner_neg_right,hn] at he
    linarith)

#print axioms capTrace.unique_nonopposite
#print axioms capTrace.unique_same

end NonLocalLib.Kernel.Slicing
