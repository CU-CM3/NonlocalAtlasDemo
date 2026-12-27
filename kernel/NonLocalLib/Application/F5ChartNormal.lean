module

public import NonLocalLib.Application.F5ChartTangency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A transverse tangent normal for every sufficiently flat minimizer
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

theorem to_cone (ha : 0 < α) (hv : Tracks E v α)
    (hc : Crossing E v α N) (hN : (2 + cost α) * amplitude α N < 1/8) :
    ∃ w, Cone E (v N) w α (radius N) (error α N) := by
  obtain ⟨w,hu,hw⟩ := limiting_normal ha hv hc
  refine ⟨w,hu,?_,fun x hx hr => ?_,fun x hx => ?_⟩
  · have hh := hw N le_rfl w
    rw [real_inner_self_eq_norm_sq,hu,real_inner_comm w (v N)] at hh
    norm_num at hh
    linarith [amp_pos α N]
  · refine (near_bound ha hv hw hx hr).1.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hN.le (norm_nonneg x)]
  have h₁ : 0 < radius N ^ α := Real.rpow_pos_of_pos (rad_pos N) _
  have h₂ : 0 < (2 + cost α)*(2:ℝ)^α := by have := cost_pos ha; positivity
  rcases lt_or_ge ‖x‖ (radius N) with hr|hr
  · refine (near_bound ha hv hw hx hr).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (inv_pos.mpr h₁).le) (by positivity)) (norm_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [hu]
  have h₃ := Real.rpow_le_rpow (rad_pos N).le hr ha.le
  calc
    _ = (radius N ^ α)⁻¹ * radius N ^ α := (inv_mul_cancel₀ h₁.ne').symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left h₂.le) h₃ h₁.le (error_pos ha N).le

variable [NeZero n]

theorem centered (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α < s) :
    ∃ N : ℕ, ∀ E : Set X, MeasurableSet E → Minimal s (ball 0 1) E →
      (0:X) ∈ edge E → ∀ e, slab E e 1 (width α N) →
      ∃ w, Cone E e w α (radius N) (error α N) := by
  obtain ⟨k,hk⟩ := infinite_slabs hs hs' ha ha' (harnack (n:=n) hs hs' ha ha')
    (regularity hs hs' ha ha')
  obtain ⟨δ,hδ,hd⟩ := cross_threshold (n:=n) hs hs'
  have hz := amp_vanish ha
  have hz' : Tendsto (fun i => (2 + cost α) * amplitude α i) atTop (𝓝 0) :=
    by simpa using hz.const_mul (2+cost α)
  obtain ⟨N,hkn,h₁,h₂,h₃⟩ := ((eventually_ge_atTop k).and
    ((hz.eventually (gt_mem_nhds hδ)).and
    ((hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))).and
    (hz'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)))))).exists
  refine ⟨N, fun E he hm h₀ e hf => ?_⟩
  have hb : ∀ i, i ≤ N → slab E e (radius i) (width α i) := by
    intro i hi
    have hr : radius i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact ⟨hf.1,fun x hx hx' => (hf.2 _ hx (hx'.trans_le hr)).trans (band_anti ha hi)⟩
  obtain ⟨u,hu⟩ := hk E he hm h₀ (fun i hi => ⟨e,hb i (hi.trans hkn)⟩)
  let v := fun i => if i ≤ N then e else u i
  have hv : Tracks E v α := by
    intro i
    unfold v
    split
    · exact hb _ (by assumption)
    rw [width_eq]
    exact hu _
  have hc : Crossing E v α N := by
    intro i hi
    have h := rescale_history ha he hm h₀ (show finiteFlat E α i from
      fun j _ => ⟨v j,hv j⟩)
    have ha₁ := amp_anti ha hi
    exact ⟨ha₁.trans_lt h₂, hd _ _ h.measurable measurableSet_ball h.min
      (ball_subset_ball (one_le_pow₀ (by norm_num))) h.atZero _ _ _ le_rfl
      (ha₁.trans_lt h₁) (at_unit (hv i))⟩
  simpa [v] using to_cone ha hv hc h₃

#print axioms centered

end NonLocalLib.Application.F5.Chart
