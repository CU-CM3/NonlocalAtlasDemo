module

public import NonLocalLib.Application.F5ContinueDilation
public import NonLocalLib.Application.F5RoundTwoSlabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Half-space tangents and actual boundary points

Boundary is the representative used in Section 4. Every ball about
the point meets both phases in positive measure. This makes all
pointwise assertions invariant under changes to null sets.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s r R : ℝ} {E F : Set (Space n)}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def edge (E : Set X) : Set X := {x | Boundary x E}

theorem edge_dilate (hr : 0 < r) (E : Set X) :
    edge (r • E) = r • edge E := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  constructor
  · intro h
    have h' := dilate_boundary (inv_pos.mpr hr) (show Boundary x (r • E) from h)
    rw [inv_smul_smul₀ hr.ne'] at h'
    exact h'
  intro h
  have h' := dilate_boundary hr (show Boundary (r⁻¹ • x) E from h)
  rw [smul_inv_smul₀ hr.ne'] at h'
  exact h'

def side (v : X) : Set X := {x | 0 < ⟪v,x⟫}

theorem small_disagreement {A : ℕ → Set X} {v : X}
    (h : localL1 A (side v)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, (vol).real {y ∈ ball 0 2 | ¬ (y ∈ A j ↔ 0 < ⟪v,y⟫)} < d := by
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h 2 (by norm_num))
  rw [ENNReal.toReal_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hd)] with j hj
  have eq : {y ∈ ball (0:X) 2 | ¬ (y ∈ A j ↔ 0 < ⟪v,y⟫)} =
      ball 0 2 ∩ symmDiff (A j) (side v) := by
    ext y
    simp only [mem_inter_iff,mem_symmDiff,side,mem_ofPred_eq]
    tauto
  rw [eq]
  exact hj

variable [NeZero n]

theorem boundary_flat {A : ℕ → Set X} {v : X}
    (hs : 0 < s) (hs' : s < 1) (hv : ‖v‖ = 1)
    (h : localL1 A (side v))
    (ha : ∀ᶠ j in atTop, MeasurableSet (A j))
    (hm : ∀ᶠ j in atTop, Minimal s (ball 0 2) (A j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ edge (A j), ‖x‖ < 1 → |⟪v,x⟫| ≤ ε := by
  obtain ⟨c,hc,hc'⟩ := density n hs hs'
  let r := min (1:ℝ) ε
  have hr : 0 < r := lt_min zero_lt_one hε
  have hr' : r ≤ 1 := min_le_left _ _
  have hn : 0 < c*r^n := by positivity
  filter_upwards [small_disagreement h hn,ha,hm] with j hj hj' hj''
  let S := edge (A j) ∩ ball 0 1
  have sub : ∀ x ∈ S, ball x r ⊆ ball 0 2 := by
    intro x hx z hz
    have h₁ := mem_ball_zero_iff.mp hx.2
    have h₂ : ‖z-x‖ < r := by simpa only [mem_ball,dist_eq_norm] using hz
    rw [mem_ball_zero_iff]
    linarith [norm_sub_norm_le z x]
  have both : ∀ x ∈ S, c*r^n ≤ (vol).real (ball x r ∩ A j) ∧
      c*r^n ≤ (vol).real (ball x r \ A j) := by
    intro x hx
    have hd := (hc' _ _ hj' x hx.1 r hr).2 measurableSet_ball hj''
    have h₁ := hd.1 (inter_subset_right.trans (sub x hx))
    have h₂ := hd.2 (inter_subset_right.trans (sub x hx))
    rw [inter_comm] at h₁
    rw [inter_comm,← sdiff_eq] at h₂
    exact ⟨h₁,h₂⟩
  intro x hx hz
  exact (halfspaceSlab hv r _ sub both measure_ball_lt_top.ne hj x
    ⟨hx,mem_ball_zero_iff.mpr hz⟩).trans (min_le_right _ _)

-- claim: F5-t9-4@1
/-- Theorem 9.4, PDF p. 27. A local L¹ tangent half-space yields
arbitrarily thin slabs in the original variables on the given scales.
Both phase density bounds are deduced from perimeter minimality.
Converting this flatness to a regular chart still needs Theorem 6.1. -/
theorem tangent_flat {v : X} {L : ℕ → ℝ}
    (hs : 0 < s) (hs' : s < 1) (hv : ‖v‖ = 1) (he : MeasurableSet E)
    (hm : IsMinOn (perimeter s (ball 0 1)) (admissible (ball 0 1) E) E)
    (hl : Tendsto L atTop atTop) (h : localL1 (fun j => L j • E) (side v)) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ edge E, ‖x‖ < (L j)⁻¹ → |⟪v,x⟫| ≤ ε * (L j)⁻¹ := by
  intro ε hε
  have hp := hl.eventually (eventually_gt_atTop 0)
  have ha := hp.mono fun _ hj => measurable_dilate hj he
  have h₂ : ∀ᶠ j in atTop, Minimal s (ball 0 2) (L j • E) := by
    filter_upwards [hp,hl.eventually (eventually_ge_atTop 2)] with j hj h₂j
    have hh := dilate_min hj measurableSet_ball he (unit_finite hs hs' he hm)
    rw [dilate_unit hj] at hh
    exact shrink measurableSet_ball (measurable_dilate hj he) hh (ball_subset_ball h₂j)
  filter_upwards [boundary_flat hs hs' hv h ha h₂ hε,hp] with j hj hl'
  intro x hx hx'
  have hy : L j • x ∈ edge (L j • E) := by rw [edge_dilate hl']; exact smul_mem_smul_set hx
  have hy' : ‖L j • x‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg hl'.le]
    exact (mul_lt_mul_of_pos_left hx' hl').trans_eq (mul_inv_cancel₀ hl'.ne')
  have hh := hj _ hy hy'
  rw [real_inner_smul_right,abs_mul,abs_of_pos hl',mul_comm] at hh
  rwa [← div_eq_mul_inv,le_div_iff₀ hl']

#print axioms tangent_flat

end NonLocalLib.Application.F5.Blowup
