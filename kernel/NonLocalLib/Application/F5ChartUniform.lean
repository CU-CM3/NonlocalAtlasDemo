module

public import NonLocalLib.Application.F5ChartMoving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform transverse tangent estimates in the interior of the chart
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {N k : ℕ} {v : ℕ → Space n}

structure TangentAt (E : Set X) (p e w : X) (α C : ℝ) : Prop where
  unit : ‖w‖ = 1
  transverse : 7/8 ≤ |⟪w,e⟫|
  slope : ∀ q ∈ edge E, ‖q‖ < 3/4 →
    |⟪w,q-p⟫| ≤ ‖q-p‖/8 ∨ |⟪e,q-p⟫| ≤ ‖q-p‖/8
  power : ∀ q ∈ edge E, |⟪w,q-p⟫| ≤ C * ‖q-p‖^α * ‖q-p‖

def Good (E : Set X) (e : X) (α C : ℝ) : Prop :=
  ∀ p ∈ edge E, ‖p‖ < 3/4 → ∃ w, TangentAt E p e w α C

theorem return_cone (hf : slab E e 1 δ) (hp : p ∈ edge E)
    (hb : ‖p‖ < 3/4) (hd : 64*δ ≤ r) (hc : Cone (zoom E p) e w α r C) :
    TangentAt E p e w α (C * (4:ℝ)^α) := by
  refine ⟨hc.unit,hc.transverse,fun q hq hq' => ?_,fun q hq => ?_⟩
  · rcases lt_or_ge ‖(4:ℝ) • (q-p)‖ r with h|h
    · left
      have hh := hc.localBound _ (zoom_edge hq p) h
      rw [real_inner_smul_right,abs_mul,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ)<4)] at hh
      linarith
    right
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤4)] at h
    rw [inner_sub_right]
    exact (abs_sub _ _).trans (by linarith [hf.2 _ hq (by linarith),hf.2 _ hp (by linarith)])
  have hh := hc.power _ (zoom_edge hq p)
  rw [real_inner_smul_right,abs_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<4),Real.mul_rpow (by norm_num) (norm_nonneg _)] at hh
  linarith only [hh]

variable [NeZero n]

theorem interior (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α < s) :
    ∃ a > (0:ℝ), ∃ C > (0:ℝ), ∀ E : Set X, MeasurableSet E → Minimal s (ball 0 1) E →
      ∀ e, slab E e 1 a → Good E e α C := by
  obtain ⟨N,hN⟩ := centered (n:=n) hs hs' ha ha'
  have hw : 0 < width α N := mul_pos (rad_pos N) (amp_pos α N)
  have ht := rad_pos N
  have hc := error_pos ha N
  let a := min (width α N/8) (radius N/64)
  refine ⟨a,by unfold a; positivity,error α N*(4:ℝ)^α,by positivity,?_⟩
  intro E he hm e hf p hp hb
  have hh : 8*a ≤ width α N := by linarith [show a ≤ width α N/8 from min_le_left _ _]
  have hh' : 64*a ≤ radius N := by linarith [show a ≤ radius N/64 from min_le_right _ _]
  have h₀ : (0:X) ∈ edge (zoom E p) := by simpa using zoom_edge hp p
  obtain ⟨w,hw'⟩ := hN _ (measurable_dilate (by norm_num : (0:ℝ)<4) (recenter_meas p he))
    (zoom_min he hm hb) h₀ e (zoom_slab hf hp hb hh)
  exact ⟨w,return_cone hf hp hb hh' hw'⟩

#print axioms interior

end NonLocalLib.Application.F5.Chart
