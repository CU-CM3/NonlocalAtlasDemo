module

public import NonLocalLib.Application.H9ContinueErrorOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · A dimensionless compact set for the truncated contours

The first coordinate is τ times the radius, the second is the angle.
All arcs below the cutoff and both rays are included. At radius zero
we retain the limiting direction instead of including the singular
point in the resolvent estimates.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

def region (θ : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 Real.pi ×ˢ Icc (-θ) θ) ∪ (Icc 0 (cutoffRadius 1 θ) ×ˢ {θ,-θ})

def normal (k : ℕ) (r φ : ℝ) := direction φ * ratio k (point r φ)

theorem direction_unit (φ : ℝ) : ‖direction φ‖ = 1 := by
  simp [direction,norm_exp]

theorem point_norm (hr : 0 ≤ r) (φ : ℝ) : ‖point r φ‖ = r := by
  rw [point,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,direction_unit,
    mul_one]

theorem point_scale (r x φ : ℝ) : (x:ℂ)*point r φ = point (x*r) φ := by
  rw [point,point,ofReal_mul,mul_assoc]

theorem normal_eq (k : ℕ) (r φ : ℝ) :
    (r:ℂ)*normal k r φ = discrete k (point r φ) := by
  rw [normal,← mul_assoc,← point,ratio_eq]

theorem normal_continuous (k : ℕ) : Continuous fun p : ℝ × ℝ => normal k p.1 p.2 := by
  have h := ratio_continuous k
  unfold normal point direction
  fun_prop

theorem normal_error (hk : 1 ≤ k) (hr : 0 ≤ r) (hr' : r ≤ R) (φ : ℝ) :
    ‖normal k r φ - direction φ‖ ≤ (Real.exp R)^k * r^k := by
  have hz : ‖point r φ‖ ≤ R := (point_norm hr φ).trans_le hr'
  rw [normal,← mul_sub_one,Complex.norm_mul,direction_unit,one_mul]
  simpa only [point_norm hr] using ratio_order hk hz

theorem region_compact (θ : ℝ) : IsCompact (region θ) :=
  (isCompact_Icc.prod isCompact_Icc).union
    (isCompact_Icc.prod ((Set.finite_singleton (-θ)).insert θ).isCompact)

structure Stable (k : ℕ) (α : ℝ) (cfl : Prop) (β θ : ℝ) : Prop where
  order : 1 ≤ k
  six : k ≤ 6
  pos : 0 < α
  angle : Real.pi/2 < θ
  limit : θ < Real.pi
  angular : θ*α < Real.pi
  test : ∀ τ δ R, Sector τ δ R θ →
    Real.exp (-(2*τ*R*Real.cos θ)) ≤ 17/16 ∧ ∀ z ∈ sheet τ δ R θ, safe k α cfl β z

theorem stable_exists (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 2)
    (ht : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → safe k α cfl β z) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), Stable k α cfl β θ := by
  have hup : Real.pi / 2 < min Real.pi (Real.pi/α) :=
    lt_min (half_lt_self Real.pi_pos) ((lt_div_iff₀ ha).mpr (by nlinarith only [Real.pi_pos,ha']))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hup),
    (stable_sheet hk hk' ha ha' ht).filter_mono nhdsWithin_le_nhds] with θ h h' ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h'
  exact ⟨hk,hk',ha,h,h₁,(lt_div_iff₀ ha).mp h₂,ht⟩

theorem Stable.radius (a : Stable k α cfl β θ) : Real.pi ≤ cutoffRadius 1 θ := by
  have h := cutoff_sector zero_lt_one Real.pi_pos (by simp) a.angle a.limit
  exact h.ray

theorem Stable.bounds (a : Stable k α cfl β θ) (hp : (r,φ) ∈ region θ) :
    0 ≤ r ∧ r ≤ cutoffRadius 1 θ ∧ |φ| ≤ θ := by
  rcases hp with hp|hp
  · exact ⟨hp.1.1,hp.1.2.trans a.radius,abs_le.mpr hp.2⟩
  have h := hp.1
  have hθ := Real.pi_div_two_pos.trans a.angle
  have hh : φ = θ ∨ φ = -θ := hp.2
  exact ⟨h.1,h.2,by rcases hh with rfl|rfl <;> simp [abs_of_pos hθ]⟩

theorem Stable.region_sheet (a : Stable k α cfl β θ) (hp : (r,φ) ∈ region θ) (hr : 0 < r) :
    ∃ d : ℝ, Sector 1 d (cutoffRadius 1 θ) θ ∧
      exp (-point r φ) ∈ H9Continue.sheet 1 d (cutoffRadius 1 θ) θ := by
  have hθ := Real.pi_div_two_pos.trans a.angle
  rw [show exp (-point r φ) = diskPoint 1 (point r φ) by simp [diskPoint]]
  rcases hp with hp|hp
  · have hr' : r ≤ Real.pi := hp.1.2
    refine ⟨r,cutoff_sector zero_lt_one hr (by simpa using hr') a.angle a.limit,
      .inr ⟨point r φ,?_,rfl⟩⟩
    have hf : -θ ≤ φ ∧ φ ≤ θ := hp.2
    rcases le_total 0 φ with h|h
    · have hm : φ ∈ uIcc 0 θ := by rw [uIcc_of_le hθ.le]; exact ⟨h,hf.2⟩
      exact .inl (subset_convexHull ℝ _ (.inl (.inl (mem_image_of_mem _ hm))))
    · have hm : φ ∈ uIcc 0 (-θ) := by rw [uIcc_of_ge (neg_nonpos.mpr hθ.le)]; exact ⟨hf.1,h⟩
      exact .inr (subset_convexHull ℝ _ (.inl (.inl (mem_image_of_mem _ hm))))
  · let d := min r Real.pi
    have hd := lt_min hr Real.pi_pos
    have hd' : d ≤ r := min_le_left _ _
    have hg := cutoff_sector zero_lt_one hd
      (by simp) a.angle a.limit
    have hm : r ∈ uIcc d (cutoffRadius 1 θ) := by rw [uIcc_of_le hg.ray]; exact ⟨hd',hp.1.2⟩
    refine ⟨d,hg,.inr ⟨point r φ,?_,rfl⟩⟩
    have hh : φ = θ ∨ φ = -θ := hp.2
    rcases hh with rfl|rfl
    · exact .inl (subset_convexHull ℝ _ (.inl (.inr
        (mem_image_of_mem (fun t => point t _) hm))))
    · exact .inr (subset_convexHull ℝ _ (.inl (.inr
        (mem_image_of_mem (fun t => point t _) hm))))

#print axioms Stable.region_sheet

end NonLocalLib.Application.H9Continue
