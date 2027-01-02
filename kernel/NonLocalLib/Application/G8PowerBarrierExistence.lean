module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierUpdate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a bounded solution of (15) even off the reach of every label
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable [Fintype ι]

variable {M : ℝ}

def bounded (z : ℕ → Vec d) (L : ι → Vec d) (n : ℕ) (u : Vec d → ℝ) (M : ℝ) :=
  ∀ k, |u (node z L n k)| ≤ M

theorem exists_solution (z : ℕ → Vec d) (n : ℕ) (hi : Function.Injective L) (hm : 0 ≤ M)
    (hg : ∀ j, |g j| ≤ M) (hh : 0 < h) (hη : Radial η B) (w : Vec d → ℝ≥0∞) :
    ∃ u, Barrier.solves z L g n η h w u ∧ bounded z L n u M := by
  let _ : Fact (-M ≤ M) := ⟨by linarith⟩
  let G : ι → Icc (-M) M := fun i => ⟨g i,abs_le.mp (hg i)⟩
  let E := Function.extend L G (fun _ => (⟨0,neg_nonpos.mpr hm,hm⟩ : Icc (-M) M))
  have ha (x y : Vec d) : 0 ≤ edge η h w x y := mul_nonneg (by positivity)
    (hη.bound _ (show 0 ≤ dist y x/h by positivity)).1
  let A := iterate (node z L n) (edge η h w) ha (range L) E
  let v := OrderHom.lfp A
  let u : Vec d → ℝ := fun x => (v x).val
  have he (x : Vec d) : (A v x).val = u x := congrArg Subtype.val (congrFun A.map_lfp x)
  refine ⟨u,⟨?_,?_⟩,fun k => abs_le.mpr (v (node z L n k)).property⟩
  · intro i
    have hE : E (L i) = G i := hi.extend_apply _ _ _
    rw [← he]
    simp [A,iterate,hE,G]
  · intro k hk
    apply residual_zero (node z L n) ha
    have ht := he (node z L n k)
    have hk' : ¬ ∃ y, L y = node z L n k := hk
    simpa [A,iterate,hk',u] using ht

end NonLocalLib.Application.G8.PowerBarrier
