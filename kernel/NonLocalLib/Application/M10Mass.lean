module

public import NonLocalLib.Application.M10Flow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Where can the indeterminacy of the graph selection occur?

A nontrivial phase fixes the additive constant. Conservation then gives
uniqueness of all three fields whenever the initial mean is nonzero.
This uses no pointwise positive lower bound on the phase.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

theorem mean_pair (u : Field d) : mean u = ⟪u,Const (prob d) 1⟫ := by
  rw [mean,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [const_ae (prob d) 1] with x hx
  simp [hx]

variable {K : Kernel d} {a : Field d} {c e : Path d}

theorem conserved (h : Solution K a c) {t : ℝ} (ht : t ∈ Icc 0 1) :
    mean (c.u t) = mean a := by
  have he := (h.equation.integrated zero_le_one).balance t ht _ _ (grad_const 1)
  rw [inner_sub_left,inner_zero_right,neg_zero,h.initial] at he
  rw [mean_pair,mean_pair]
  exact sub_eq_zero.mp he

theorem singleton {r z w : ℝ} (hr : r ≠ 0) (hz : Supports r z) (hw : Supports r w) :
    z = w := by
  rcases hr.lt_or_gt with h|h
  · exact ((below h).mp hz).trans ((below h).mp hw).symm
  exact ((above h).mp hz).trans ((above h).mp hw).symm

theorem restricted_shift {u q r : Field d} {s : ℝ} (hq : selection Supports u q)
    (hr : selection Supports u r) (he : q-r = Const (prob d) s) (hs : s ≠ 0) :
    u = Const (prob d) 0 := by
  have he' := Lp.coeFn_sub q r
  rw [he] at he'
  apply Lp.ext
  filter_upwards [hq,hr,he',const_ae (prob d) s,const_ae (prob d) 0] with x hx hy h hc hz
  rw [hz]
  by_contra hne
  rw [hc,Pi.sub_apply,singleton hne hx hy,sub_self] at h
  exact hs h

theorem shift_only_at_zero (hk : ∀ x y, 0 ≤ K x y) (hc : Solution K a c)
    (he : Solution K a e) :
    ∀ᵐ t ∂time 1, c.u t ≠ Const (prob d) 0 → c.m t = e.m t ∧ c.q t = e.q t := by
  obtain ⟨hu,_,hv⟩ := shift hk hc he
  filter_upwards [hv,hc.equation.law,he.equation.law,
    show ∀ᵐ t ∂time 1, t ∈ Icc 0 1 from ae_restrict_mem measurableSet_Icc]
    with t h h₁ h₂ ht
  intro hn
  obtain ⟨s,hm,hq⟩ := h
  have hz : s = 0 := by
    by_contra hs
    exact hn (restricted_shift h₁.2.2.1 (by rw [hu ht]; exact h₂.2.2.1) hq hs)
  have hv : Const (prob d) s = 0 := by rw [const_smul,hz,zero_smul]
  exact ⟨sub_eq_zero.mp (hm.trans hv),sub_eq_zero.mp (hq.trans hv)⟩

theorem nonzero_mean (hk : ∀ x y, 0 ≤ K x y) (hc : Solution K a c)
    (he : Solution K a e) (ha : mean a ≠ 0) : Same c e := by
  have hv : ∀ᵐ t ∂time 1, c.m t = e.m t ∧ c.q t = e.q t := by
    filter_upwards [shift_only_at_zero hk hc he,
      show ∀ᵐ t ∂time 1, t ∈ Icc 0 1 from ae_restrict_mem measurableSet_Icc] with t h ht
    apply h
    intro hu
    apply ha
    rw [← conserved hc ht,hu,mean_const]
  exact ⟨(shift hk hc he).1,hv.mono fun _ h => h.1,hv.mono fun _ h => h.2⟩

end NonLocalLib.Application.M10.Flow
