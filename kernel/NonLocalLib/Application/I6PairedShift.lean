module
public import NonLocalLib.Application.I6WeakShift
public import NonLocalLib.Application.I6InverseShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Reversing the perturbation without a regularity assumption on the comparison problem
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form

variable (D : Form T B A) [CompleteSpace F]
variable {c δ m ε : ℝ}

theorem paired_data (ht : 0 ≤ c*m) (hs : ∀ y, B.inc.adjoint y ∈ D.strong)
    (x : Lp ℝ 2 (baseVol T)) :
    ∃ (v : F) (y : Lp ℝ 2 (baseVol T)), v ∈ D.strong ∧
      B.inc.adjoint (x - (c*m) • B.inc v) = v ∧ D.poisson (y - m • B.inc v) v := by
  obtain ⟨v,hv⟩ := raised_exists B ht x
  have hh : v ∈ D.strong := hv ▸ hs (x - (c*m) • B.inc v)
  obtain ⟨q,hq⟩ := hh
  let y := ∑ i, -rowEntry T (frame d i) (frame d i) q
  refine ⟨v,y + m • B.inc v,⟨q,hq⟩,hv,?_⟩
  rw [add_sub_cancel_right]
  exact D.hessian_laplace hq

theorem paired_sub {v w : F} {x y p q : Lp ℝ 2 (baseVol T)}
    (hx : B.inc.adjoint (x - (c*m) • B.inc v) = v)
    (hy : B.inc.adjoint (y - (c*m) • B.inc w) = w)
    (hp : D.poisson (p - m • B.inc v) v)
    (hq : D.poisson (q - m • B.inc w) w) :
    B.inc.adjoint (x-y - (c*m) • B.inc (v-w)) = v-w ∧
      D.poisson (p-q - m • B.inc (v-w)) (v-w) := by
  constructor
  · rw [map_sub B.inc,smul_sub,sub_sub_sub_comm,map_sub,hx,hy]
  intro t
  rw [map_sub,smul_sub,sub_sub_sub_comm,inner_sub_left,hp t,hq t,map_sub,inner_sub_left]

namespace Entries
variable {D : Form T B A} (M : D.Entries)
include M in
theorem reverse_shift (ha : 1 ≤ A) (he : Elliptic D) (hd : D.nearScalar c δ)
    (hδ : 0 ≤ δ) (hc : 0 < c) (ht : 0 ≤ c*m) (hε : 0 < ε)
    (hb : (d:ℝ)^2*δ*Real.sqrt A + 2*ε < 1)
    (hg : ((d:ℝ)^2*M.l)^2*A ≤ ε^2*(2*(c*m))) (hr : A ≤ ε*(c*m))
    (hs : ∀ x, B.inc.adjoint x ∈ D.strong) (g : Lp ℝ 2 (baseVol T)) :
    g ∈ D.lapLoads m := by
  choose v f hv hx hf using D.paired_data ht hs
  have ho : Function.Surjective f := by
    apply relative_onto f hc (by positivity) hb
    intro x y
    obtain ⟨h₁,h₂⟩ := D.paired_sub (hx x) (hx y) (hf x) (hf y)
    have h := M.shifted_error ha he hd hδ ht hε hg hr
      (D.strong.sub_mem (hv x) (hv y)) h₂ h₁
    rwa [sub_add_cancel] at h
  obtain ⟨x,rfl⟩ := ho g
  exact ⟨v x,hv x,hf x⟩

#print axioms paired_data
#print axioms paired_sub
#print axioms reverse_shift

end Entries

end Form

end NonLocalLib.Application.I6.Graded.Fifth
