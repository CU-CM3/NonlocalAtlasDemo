module

public import NonLocalLib.Kernel.AbsoluteGraph
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A unique selection at each index need not converge

Every positive parameter gives a nonzero state with a unique sign.
The two explicit sequences have distinct graph limits over the same
limiting state. No choice of a value at the limit fixes the full family.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SelectionLimit

open Filter Topology Metric Set
open scoped Classical

open Function

open NonLocalLib.Kernel.AbsoluteGraph

def seq (j n : ℕ) := (↑(2*n + 2 + j) : ℝ)⁻¹
def side (ε : ℝ) := if ∃ n, ε = seq 0 n then (1 : ℝ) else -1
def state (ε : ℝ) := ε * side ε

theorem seq_pos (j n : ℕ) : 0 < seq j n := by unfold seq; positivity

theorem seq_limit (j : ℕ) : Tendsto (seq j) atTop (𝓝[>] 0) := by
  have h : Tendsto (fun n => 2*n + 2 + j) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n + 2 + j; omega) tendsto_id
  exact tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.comp h)

@[simp] theorem positive_side (n : ℕ) : side (seq 0 n) = 1 := by
  unfold side
  exact ite_eq_left ⟨n,rfl⟩

@[simp] theorem negative_side (n : ℕ) : side (seq 1 n) = -1 := by
  unfold side
  apply ite_eq_right
  rintro ⟨m,h⟩
  have he : 2*n+2+1 = 2*m+2+0 := Nat.cast_injective (R := ℝ) (inv_injective h)
  omega

theorem side_norm (ε : ℝ) : |side ε| = 1 := by
  unfold side
  split <;> norm_num

theorem state_norm {ε : ℝ} (he : 0 < ε) : |state ε| = ε := by
  rw [state,abs_mul,side_norm,abs_of_pos he,mul_one]

theorem forced {ε : ℝ} (he : 0 < ε) {s : ℝ} :
    Supports (state ε) s ↔ s = side ε := by
  unfold state side
  split
  · exact above (by positivity)
  exact below (by linarith)

theorem state_limit : Tendsto state (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact (state_norm h).symm

theorem no_limit (z : ℝ) : ¬ Tendsto side (𝓝[>] 0) (𝓝 z) := by
  intro h
  have hp : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 z) := by
    simpa [comp_def] using h.comp (seq_limit 0)
  have hm : Tendsto (fun _ : ℕ => (-1:ℝ)) atTop (𝓝 z) := by
    simpa [comp_def] using h.comp (seq_limit 1)
  have ha := tendsto_nhds_unique hp tendsto_const_nhds
  have hb := tendsto_nhds_unique hm tendsto_const_nhds
  linarith

theorem separated {f : ℝ → ℝ} (he : f =ᶠ[𝓝[>] 0] side) (z : ℝ) :
    ¬ Tendsto f (𝓝[>] 0) (𝓝 z) := fun h => no_limit z (h.congr' he)

end NonLocalLib.Kernel.SelectionLimit
