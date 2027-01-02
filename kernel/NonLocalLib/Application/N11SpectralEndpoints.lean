module

public import NonLocalLib.Application.N11RatioAttained
public import NonLocalLib.Application.N11Sharpness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — the spectral ratios on both families are genuine extremal ratios

This checks positivity and attainment for every eligible mesh and every
member of the graded family, including the actual row-scaled maps.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Triangulation NonLocalLib.Kernel.Corner.Grid NonLocalLib.Kernel.Slicing

namespace Triangulation

variable {d : ℕ} [NeZero d] {ι σ : Type*} [Fintype ι] [Nonempty ι] [Fintype σ]
    {s c C hmin h : ℝ} {φ : ι → Space d → ℝ}
    (m : Triangulation φ (2*s) C hmin h)
    {P : ∀ i, Faces (m.T i) σ} (M : Interfaces P)

include m in
theorem p1_endpoints (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hc : 0 < c) :
    Attains (stiffness (2*s) c φ) ∧ Attains (symmetricStiffness (2*s) c φ) := by
  obtain ⟨hu,hv,ha,hb⟩ := m.p1_spectra hp hs hl hc
  have hb' := m.mesh.pos
  have hx := m.first
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨attains_of_interval stiffness_symm (by positivity) ha,
    attains_of_interval scaled_symm (by positivity) hb⟩

theorem paper_endpoints (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) :
    Attains (m.paperMatrix M) ∧ Attains (m.paperScaled M) ∧ Attains (m.rowScaled M) := by
  obtain ⟨he,hr⟩ := m.identify M hp hl
  have h := m.p1_endpoints hp hs hl (half_pos (normalizer_pos (d:=d) hp hl))
  have hg : Attains (m.paperScaled M) := by
    rw [paperScaled,he,hr]
    exact h.2
  exact ⟨he.symm ▸ h.1,hg,attains_congr (m.row_spectrum M hp hs hl) hg⟩

#print axioms p1_endpoints
#print axioms paper_endpoints

end Triangulation

namespace Refined

theorem graded_endpoints {s : ℝ} (hp : 0 < s) (ht : 2*s < 1) {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) : Attains (matrix s hm n) ∧ Attains (preconditioned s hm n) := by
  have hl : s < 1 := by linarith
  have hs : 2*s < ((2:ℕ):ℝ) := by norm_num; linarith
  have hc := half_pos (normalizer_pos (d:=2) hp hl)
  let M := triangulation hm n ht
  have he := M.p1_endpoints hp hs hl hc
  have hi := M.mesh.entries_positive (show 0 < 2*s by positivity) hs (by linarith) hc
  exact ⟨he.1,attains_congr (left_spectrum hi) he.2⟩

#print axioms graded_endpoints

end Refined

end NonLocalLib.Application.N11.Critical
