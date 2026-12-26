module

public import NonLocalLib.Application.F5StationaryLower
public import NonLocalLib.Application.F5StationaryLogarithm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a minimizing interface cannot retain high points at every scale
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

theorem Approx.no_spikes [NeZero n] (m : Approx b Ω E)
    (he : MeasurableSet E) (hrep : Representative Ω E)
    (hB : 0 < B) (hc : c ∈ Ioc (0:ℝ) 1) (hu : ‖e‖ = 1)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), closedBall x (2*r) ⊆ Ω ∧
      (∀ y ∈ closedBall x r, y ∉ E → -(B*r^2) < height x e y) ∧
      ∃ z ∈ frontier E, z ∈ ball x (r/4) ∧ c*r ≤ height x e z) : False := by
  obtain ⟨L,hL,hb⟩ := slope_bound
  obtain ⟨M,hM,hM'⟩ := roofSlope_bound
  have hC : 0 < c*(areaMin n L*(c/8)^n) :=
    mul_pos hc.1 (mul_pos (areaMin_pos n hL) (pow_pos (div_pos hc.1 (by norm_num)) _))
  have hD := mul_pos hM (areaMax_pos n hL)
  obtain ⟨A,ha,d,hd,R,hR,hs⟩ := choose_penalty hC hD hB
  refine m.no_uniform_rise x hd ?_
  filter_upwards [h,Ioo_mem_nhdsGT hR] with r hh hr
  obtain ⟨ho,h₁,z,hz,h₂,h₃⟩ := hh
  have hzo : z ∈ Ω := ho (mem_closedBall.mpr (by linarith [mem_ball.mp h₂,hr.1]))
  exact m.rate_lower he hL hb hB hM hM' ha hc hu hr.1 ho h₁ h₂ h₃ (hrep z hzo hz) (hs r hr.2)

#print axioms Approx.no_spikes

end NonLocalLib.Application.F5.ClassicalArea
