module

public import NonLocalLib.Application.E6ContinueShort
public import NonLocalLib.Application.E6ContinuePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Pointwise derivative against every bounded energy test

The derivative is evaluated at every interior time on the strip,
for arbitrary admissible initial data. The test belongs to both the
homogeneous energy space and L^(1+1/m), as required by the resolvent.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6EulerConvergence E6TimePairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a t B : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {f : Lp ℝ 1 μ} {G : ℝ → Energy κ} {W : Energy κ} {w : X → ℝ}

theorem fixed_derivative (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (hd : Approx J) (ha : 0 < a)
    (h : Strip μ κ m a (fun t => T.evolve t.toNNReal f) G B)
    (hw : Test κ w W) (htw : E6Jump.Trace μ m w) (ht : a < t) :
    HasDerivAt (fun s : ℝ => lin μ w (T.evolve s.toNNReal f)) (-⟪G t,W⟫) t := by
  let U := fun s : ℝ => T.evolve s.toNNReal f
  let F := fun s => lin μ w (U s)
  change HasDerivAt F (-⟪G t,W⟫) t
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  let v : bounded μ := ⟨U t,h.bounded ht.le⟩
  obtain ⟨δ,hδ,hs⟩ := energy_short hκ hm hT hd (f := v) (h.lift t ht.le)
    hw htw (‖G a‖^2) (half_pos hε)
  have short (r s : ℝ) (hr : a < r) (hrs : r < s)
      (h₀ : dist (U r) (U t) < δ) (h₁ : s-r < δ) :
      |F s - F r - (s-r)*(-⟪G t,W⟫)| ≤ (s-r)*(ε/2) := by
    let g : bounded μ := ⟨U r,h.bounded hr.le⟩
    have hi := hs g h₀ (G r) (h.lift r hr.le) (h.monotone a le_rfl r hr) (s-r).toNNReal
      (Real.toNNReal_pos.mpr (sub_pos.mpr hrs))
      (by rwa [Real.coe_toNNReal _ (sub_nonneg.mpr hrs.le)])
    have he : (T.run (s-r).toNNReal g).val = U s := by
      rw [← T.agree]
      exact shift T f (ha.trans hr).le hrs.le
    rw [he,Real.coe_toNNReal _ (sub_nonneg.mpr hrs.le)] at hi
    exact hi
  have hc : Continuous U := (T.time hT.time f).comp continuous_real_toNNReal
  have h₀ := Metric.tendsto_nhds.mp (hc.tendsto t) _ hδ
  have h₁ : ∀ᶠ s in 𝓝 t, a < s ∧ dist s t < δ ∧ dist (U s) (U t) < δ :=
    Eventually.and (lt_mem_nhds ht) (Eventually.and (Metric.ball_mem_nhds t hδ) h₀)
  filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds] with s hn hs'
  have hn' : s ≠ t := hn
  simp only [slope_def_field,Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_sub' (sub_ne_zero.mpr hn'),abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn'))]
  have hh := hs'.2.1
  rw [Real.dist_eq] at hh
  rcases lt_or_gt_of_ne hn' with h'|h'
  · rw [abs_of_neg (sub_neg.mpr h')] at hh ⊢
    have hx := short s t hs'.1 h' hs'.2.2 (by linarith only [hh])
    rw [← abs_neg]
    convert hx using 1
    · congr 1
      ring
    ring
  rw [abs_of_pos (sub_pos.mpr h')] at hh ⊢
  rw [mul_comm (ε/2)]
  exact short t s ht h' (by rwa [dist_self]) hh

#print axioms fixed_derivative

end NonLocalLib.Application.E6Continue
