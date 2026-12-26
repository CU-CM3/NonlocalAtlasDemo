module

public import NonLocalLib.Application.F5StationaryViscosity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, one-sided descent for a monotone perturbation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem right_drop {F G : ℝ → ℝ} (hf : Continuous F) (hg : Monotone G)
    (hh : F 1 + G 1 < F 0 + G 0) :
    ∃ t ∈ Ico (0:ℝ) 1, ∀ s ∈ Ioc t 1, F s + G s ≤ F t + G t := by
  let S := Icc (0:ℝ) 1 ∩ {t | F 0 + G 0 ≤ F t + G t}
  have h0 : (0:ℝ) ∈ S := by simp [S]
  have hb : BddAbove S := ⟨1,fun _ hs => hs.1.2⟩
  let t := sSup S
  have ht : 0 ≤ t := le_csSup hb h0
  have ht' : t ≤ 1 := csSup_le ⟨_,h0⟩ (fun _ hs => hs.1.2)
  have hm : F 0 + G 0 ≤ F t + G t := by
    have hc : IsClosed {s | F 0 + G 0 ≤ F s + G t} :=
      isClosed_le continuous_const (hf.add continuous_const)
    have hsub : S ⊆ {s | F 0 + G 0 ≤ F s + G t} :=
      fun _ hs => hs.2.trans (add_le_add le_rfl (hg (le_csSup hb hs)))
    exact closure_minimal hsub hc (csSup_mem_closure ⟨_,h0⟩ hb)
  have hl : t < 1 := lt_of_le_of_ne ht' (fun he => (not_lt.mpr hm) (by rwa [he]))
  refine ⟨t,⟨ht,hl⟩,fun s hs => le_of_not_gt fun h => ?_⟩
  exact not_lt.mpr (show s ≤ t from le_csSup hb
    ⟨⟨ht.trans hs.1.le,hs.2⟩,hm.trans h.le⟩) hs.1

end NonLocalLib.Application.F5.ClassicalArea
