module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectPower
public import NonLocalLib.Application.C9DirectTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Power energies unbounded below on the actual zero-exterior graph
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

variable [NeZero n]


open PowerMinimum

variable {F : Space n → Space n → ℝ} {g φ : Space n → ℝ}
    {Q : Space n → Space n → Space n}


open Escape

theorem below (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hn : BrokenMinimum s p g) (B : ℝ) :
    ∃ z : Graph n p, prescribed (exterior n) s 0 z ∧
      action (exterior n) (purePower p) g z < B := by
  obtain ⟨f,hf,hm,h⟩ := hn B
  obtain ⟨z,he,hv⟩ := test_exists hs hl hp hf.1 hf.2.1
  have hx : XS s z := subset_closure (show Test s z from ⟨f,hf.1,hf.2.1,he,hv⟩)
  refine ⟨z,⟨hx,?_⟩,?_⟩
  · filter_upwards [he] with x hh hh'
    exact hh.trans (hm.2.2.2 _ hh')
  · have h₁ : value (purePower p) z.snd = cost s p f := by
      apply integral_congr_ae
      filter_upwards [hv] with x h₁
      rw [h₁]
      rfl
    have h₂ : (∫ x in exterior n, g x * z.fst x) = ∫ x in exterior n, g x * f x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s:=exterior n) he] with x h₂
      rw [h₂]
    rw [action,h₁,h₂]
    exact h

end NonLocalLib.Application.C9.Direct
