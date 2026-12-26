module

public import NonLocalLib.Application.F4ContinueBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# F4, Theorem 5.2. Comparison with ordered exterior values

The proof allows discontinuities outside the closure, and uses the
positive barrier of Assumption 5.1 for a general class of kernels.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v w q W k f g : Space n → ℝ} {K : Set (Space n → ℝ)}
  {x : Space n} {Ω : Set (Space n)} {I : Operator n} {R ε : ℝ}
local notation "X" => Space n

theorem dome_maximum (hb : Bornology.IsBounded Ω)
    (h : ∀ x ∈ closure Ω, UpperSemicontinuousAt w x)
    (he : ∀ x ∉ Ω, w x ≤ 0) (hx : x ∈ Ω) (hε : 0 < ε) (hp : ε < w x) (hR : 1 < R) :
    ∃ z ∈ Ω, ∀ y, w y + ε*dome R y ≤ w z + ε*dome R z := by
  have hc : UpperSemicontinuousOn (fun z => w z + ε*dome R z) (closure Ω) := by
    intro y hy
    exact ((h _ hy).add (continuous_const.mul (dome_regular _)).continuousAt.upperSemicontinuousAt
      ).upperSemicontinuousWithinAt _
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn (show (closure Ω).Nonempty from ⟨x,subset_closure hx⟩)
    hb.isCompact_closure
  have high : ε < w z + ε*dome R z :=
    hp.trans_le ((le_add_of_nonneg_right (mul_nonneg hε.le (dome_range hR x).1)).trans
      (hm (subset_closure hx)))
  have low (y : X) (hy : y ∉ Ω) : w y + ε*dome R y ≤ ε :=
    (add_le_of_nonpos_left (he y hy)).trans (mul_le_of_le_one_right hε.le (dome_range hR y).2)
  refine ⟨z,Classical.byContradiction fun hz' => high.not_ge (low _ hz'),fun y => ?_⟩
  by_cases hy : y ∈ Ω
  · exact hm (subset_closure hy)
  exact (low y hy).trans high.le

-- claim: F4-t5-2@1
/-- Theorem 5.2, PDF pp. 15–16. The two opposite viscosity tests
share the same continuous datum. Exterior order implies interior order
under the standing translation convention of p. 7. -/
theorem viscosity_comparison (hen : Envelope K W) (hi : Elliptic I K)
    (hbarr : PositiveBarrier K) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : Datum u) (hv : Datum v)
    (hu' : ∀ x ∈ closure Ω, UpperSemicontinuousAt u x)
    (hv' : ∀ x ∈ closure Ω, LowerSemicontinuousAt v x)
    (hf : ContinuousOn f Ω) (hU : UpperTests I u f Ω) (hV : LowerTests I v f Ω)
    (he : ∀ x ∉ Ω, u x ≤ v x) : ∀ x ∈ Ω, u x ≤ v x := by
  intro x hx
  by_contra! h
  obtain ⟨R₀,hR₀,hpos⟩ := hbarr
  obtain ⟨r,hr⟩ := hb.subset_ball 0
  let R := max R₀ r + 1
  have hR' : R₀ < R := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hR : 1 < R := hR₀.trans_lt hR'
  obtain ⟨δ,hδ,hd⟩ := hpos R hR'
  have hp : 0 < (u-v) x := sub_pos.mpr h
  obtain ⟨z,hz,hmax⟩ := dome_maximum hb
    (fun _ hy => upper_difference (hu' _ hy) (hv' _ hy))
    (fun _ hy => sub_nonpos.mpr (he _ hy)) hx (half_pos hp) (half_lt_self hp) hR
  have hz' : z ∈ ball (0:X) R := ball_subset_ball
    (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one) (hr hz)
  refine max_contradiction hR hz' hen hδ hd (half_pos hp) hmax ?_
  intro φ hφ
  have hh := global_difference hen hi ho hu hv (fun _ hy => hu' _ (subset_closure hy))
    (fun _ hy => hv' _ (subset_closure hy)) hf hf hU hV hz hφ
  rwa [sub_self] at hh

#print axioms viscosity_comparison

end NonLocalLib.Application.F4.Viscosity
