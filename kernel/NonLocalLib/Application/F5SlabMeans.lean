module

public import NonLocalLib.Application.F5SlabMarked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, weighted area as a function of radius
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

theorem Approx.mark_diff (m : Approx b Ω E) (hg' : ContDiff ℝ 1 g) (x : X) (hr : 0 < r) :
    HasDerivAt (fun t => m.area (marked g (radial x t))) (r⁻¹*m.area (marked g (spread x r))) r := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(m.total+1)
  have h := m.bound.nonneg
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*m.total < ε := by
    have hh : δ*(m.total+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [weighted_quotient hg'.continuous x hr hd,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with t ht hp
  have hf := mark_r hg' x hp
  have hg := mark_r hg' x hr
  have hh := mark_s hg' x hr
  have hs := m.area_small (((hf.sub hg).scale (t-r)⁻¹).sub (hh.scale r⁻¹)) (C := δ) ht
  rw [m.area_sub ((hf.sub hg).scale _) (hh.scale r⁻¹),m.area_scale (hf.sub hg),
    m.area_sub hf hg,m.area_scale hh] at hs
  rw [Real.dist_eq,slope_def_field]
  simpa only [div_eq_inv_mul] using hs.trans_lt he

#print axioms Approx.mark_diff

namespace Approx

variable (m : Approx b Ω E)

def mean (g : X → ℝ) (x : X) (r : ℝ) := (r*m.area (marked g (radial x r)))/r^n

theorem mean_deriv (hg : ContDiff ℝ 1 g) (x : X) (hr : 0 < r) :
    HasDerivAt (m.mean g x) (m.area (marked g (rate x r))/r^n) r := by
  have hh := ((hasDerivAt_id' r).mul (m.mark_diff hg x hr)).div (power_rate hr n)
    (pow_pos hr n).ne'
  have he : marked g (rate x r) = (1-(n:ℝ)) • marked g (radial x r) + marked g (spread x r) := by
    ext y
    simp only [marked,rate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,m.area_add ((mark_r hg x hr).scale _) (mark_s hg x hr),m.area_scale (mark_r hg x hr)]
  convert hh using 1 <;> try rfl
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem mean_const (a : ℝ) (x : X) (hr : 0 < r) :
    m.mean (fun _ => a) x r = a * m.ratioArea x r := by
  rw [mean,show marked (fun _ => a) (radial x r) = a • radial x r from rfl,
    m.area_scale (radial_weight x hr),ratioArea]
  ring

theorem mean_add (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : X) (hr : 0 < r) :
    m.mean (f+g) x r = m.mean f x r + m.mean g x r := by
  have he : marked (f+g) (radial x r) = marked f (radial x r) + marked g (radial x r) := by
    ext y; exact add_mul _ _ _
  unfold mean
  rw [he,m.area_add (mark_r hf x hr) (mark_r hg x hr)]
  ring

#print axioms mean_deriv

end Approx

end NonLocalLib.Application.F5.ClassicalArea
