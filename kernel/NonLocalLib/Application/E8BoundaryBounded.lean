module

public import NonLocalLib.Application.E8BoundaryInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation in the quotient norm for bounded extensions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

theorem approx_of_barrier (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : Whole s u)
    (hm : Matches (frontier Ω) 0 u) : Approximable s Ω u := by
  intro ε he
  obtain ⟨k,hk,he'⟩ := ((moll_barrier hm).and ((moll_limit hu).eventually (gt_mem_nhds he))).exists
  refine ⟨Ω.indicator (moll k u),u-moll k u,interior_test ho hb (moll_smooth hu k) hk,
    hu.sub (hu.mollify k),?_,he'⟩
  apply ae_restrict_of_forall_mem ho.measurableSet
  intro x hx
  exact congrArg (u x - ·) (indicator_of_mem hx (moll k u)).symm

theorem approx_transfer (hu : Whole s u)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ f, Whole s f ∧ Approximable s Ω f ∧ energy s (u-f) < ε) :
    Approximable s Ω u := by
  intro ε he
  have he' : 0 < ε/4 := by positivity
  obtain ⟨f,hf,hf',hfε⟩ := ha (ε/4) he'
  obtain ⟨φ,e,ht,he₀,he₁,heε⟩ := hf' (ε/4) he'
  refine ⟨φ,u-f+e,ht,(hu.sub hf).add he₀,?_,(energy_add (hu.sub hf) he₀).trans_lt (by linarith)⟩
  filter_upwards [he₁] with x hx
  change e x = f x - φ x at hx
  simp only [Pi.add_apply,Pi.sub_apply,hx]
  ring

theorem bounded_approx [NeZero n] (hs : 0 < s) (hl : s ≤ 1/2) (ho : IsOpen Ω)
    (hd : Bornology.IsBounded Ω) (hn : Ω.Nonempty) (hg : LocalGraphs (frontier Ω))
    (hu : Whole s u) (hb : ∀ x, |u x| ≤ B) : Approximable s Ω u := by
  apply approx_transfer hu
  intro ε he
  obtain ⟨v,hv,hm,hε⟩ := remove_boundary hs hl hd hn hg hu hb he
  exact ⟨v,hv,approx_of_barrier ho hd hv hm,hε⟩

end NonLocalLib.Application.E8.Boundary
