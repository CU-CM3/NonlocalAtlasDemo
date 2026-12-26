module

public import NonLocalLib.Application.F5ContinueProfiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Finite-depth use of the translated Harnack inequality

For each fixed depth the unscaled thickness tends to zero. We need no
single starting index valid for infinitely many translations and depths.
The open input is the one-sided Harnack alternative on translated balls.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {n : ℕ} {s α ρ b c r : ℝ} {E : Set (Space n)} {e x : Space n} {i : ℕ}
  {A : ℕ → Set (Space n)} {k : ℕ → ℕ} {v : ℕ → Space n}
local notation "X" => Space n

def Band (E : Set X) (e : X) (α : ℝ) (i : ℕ) (x : X) (r b c : ℝ) :=
  ∀ y ∈ edge E, dist y x < r → |height e α i y - c| ≤ b

def Alternative (E : Set X) (e : X) (α : ℝ) (i : ℕ) (x : X) (r b c ρ : ℝ) :=
  (∀ y ∈ edge E, dist y x < r*ρ → height e α i y ≤ c+(1-ρ^2)*b) ∨
  (∀ y ∈ edge E, dist y x < r*ρ → c-(1-ρ^2)*b ≤ height e α i y)

def shrinkage (ρ : ℝ) := 1-ρ^2/2

theorem shrinkage_pos (hρ : ρ ∈ Ioo (0:ℝ) 1) : 0 < shrinkage ρ := by
  unfold shrinkage
  nlinarith [hρ.1,hρ.2]

theorem shrinkage_lt (hρ : ρ ∈ Ioo (0:ℝ) 1) : shrinkage ρ < 1 := by
  unfold shrinkage
  nlinarith [hρ.1]

theorem band_step (hρ : ρ ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (h : Band E e α i x r b c) (ha : Alternative E e α i x r b c ρ) :
    ∃ d, Band E e α i x (r*ρ) (b*shrinkage ρ) d := by
  have hh := mul_lt_of_lt_one_right hr hρ.2
  unfold shrinkage
  rcases ha with hu|hd
  · refine ⟨c-ρ^2/2*b, fun y hy hy' => ?_⟩
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (h y hy (hy'.trans hh))).1],
      by linarith [hu y hy hy']⟩
  refine ⟨c+ρ^2/2*b, fun y hy hy' => ?_⟩
  exact abs_le.mpr ⟨by linarith [hd y hy hy'],
    by linarith [(abs_le.mp (h y hy (hy'.trans hh))).2]⟩

def TranslatedHarnack (A : ℕ → Set X) (v : ℕ → X) (α : ℝ) (k : ℕ → ℕ) :=
  ∀ l : ℕ, ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ B ≥ (1+tilt α)*((2:ℝ)^l)^(1+α),
    ∀ p : ℕ, ∀ᶠ j in atTop, ∀ x ∈ edge (A j), ‖x‖+1 < 2^l →
      ∀ c, Band (A j) (v j) α (k j) x (ρ^p) (B*shrinkage ρ^p) c →
        Alternative (A j) (v j) α (k j) x (ρ^p) (B*shrinkage ρ^p) c ρ

theorem full_distance (he : ‖e‖ = 1) {y : X} (hx : |height e α i x| ≤ b)
    (hy : |height e α i y| ≤ b) :
    dist x y ≤ dist (shadow e x) (shadow e y) + 2*b*amplitude α i := by
  rw [dist_eq_norm,dist_eq_norm]
  have h : ∀ z : X, |height e α i z| ≤ b → |⟪e,z⟫| ≤ b * amplitude α i := by
    intro z hz
    rwa [height,abs_div,abs_of_pos (amp_pos α i),div_le_iff₀ (amp_pos α i)] at hz
  have hh : ‖(⟪e,x⟫-⟪e,y⟫) • e‖ ≤ 2*b*amplitude α i := by
    rw [norm_smul,he,mul_one,Real.norm_eq_abs]
    linarith [abs_sub ⟪e,x⟫ ⟪e,y⟫,h _ hx,h _ hy]
  have heq : x-y = shadow e x-shadow e y + (⟪e,x⟫-⟪e,y⟫) • e := by
    simp only [shadow,sub_smul]
    abel
  exact (congrArg (‖·‖) heq).le.trans ((norm_add_le _ _).trans (add_le_add le_rfl hh))

variable [NeZero n]

theorem oscillation (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (hk : Tendsto k atTop atTop) (hm : ∀ j, Rescaled (A j) s α (k j))
    (hv : ∀ j, slab (A j) (v j) 1 (amplitude α (k j)))
    (hh : TranslatedHarnack A v α k) : Oscillation A v α k := by
  intro R hR ε hε
  obtain ⟨l,hl,_⟩ := choose_radius R
  obtain ⟨ρ,hρ,B,hB,hstep⟩ := hh l
  have hρ' := hρ.1
  have ht := tilt_pos ha
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hbase := bound_dyadic hs hs' ha hk hm hv l
  have hall (p : ℕ) : ∀ᶠ j in atTop, ∀ x ∈ edge (A j), ‖x‖ ≤ R →
      ∃ c, Band (A j) (v j) α (k j) x (ρ^p) (B*shrinkage ρ^p) c := by
    induction p with
    | zero =>
      filter_upwards [hbase] with j hj
      intro x hx hR'
      refine ⟨0,fun y hy hy' => ?_⟩
      rw [pow_zero] at hy'
      rw [sub_zero,pow_zero,mul_one]
      apply (hj _ hy _).trans hB
      rw [dist_eq_norm] at hy'
      linarith [norm_sub_norm_le y x]
    | succ p ih =>
      filter_upwards [ih,hstep p] with j hj hs₀
      intro x hx hR'
      obtain ⟨c,hc⟩ := hj _ hx hR'
      have hu := hs₀ _ hx (by linarith) _ hc
      rw [pow_succ,pow_succ,← mul_assoc]
      exact band_step hρ (by positivity) hc hu
  have hsmall := tendsto_pow_atTop_nhds_zero_of_lt_one (shrinkage_pos hρ).le (shrinkage_lt hρ)
  have hlim := hsmall.const_mul (2*B)
  rw [mul_zero] at hlim
  obtain ⟨p,hp⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hδ : 0 < ρ^p/2 := by positivity
  have hthin := ((amp_vanish ha).comp hk).const_mul (2*B)
  rw [mul_zero] at hthin
  refine ⟨_,hδ,?_⟩
  filter_upwards [hall p,hbase,hthin.eventually (gt_mem_nhds hδ)] with j hj hb hj'
  intro x hx y hy hx' hy' hd
  have hfull := full_distance (hv j).1
    ((hb _ hx (by linarith)).trans hB) ((hb _ hy (by linarith)).trans hB)
  have hsm : 2*B*amplitude α (k j) < ρ^p/2 := hj'
  have hyx : dist y x < ρ^p := by rw [dist_comm]; linarith
  obtain ⟨c,hc⟩ := hj x hx hx'
  have hx₁ := abs_le.mp (hc x hx (by rw [dist_self]; positivity))
  have hy₁ := abs_le.mp (hc y hy hyx)
  have hε' : 2*B*shrinkage ρ^p < ε := hp
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms oscillation

end NonLocalLib.Application.F5.Blowup
