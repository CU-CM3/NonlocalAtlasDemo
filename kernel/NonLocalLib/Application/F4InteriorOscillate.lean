module

public import NonLocalLib.Application.F4InteriorNested
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the viscosity Hölder estimate on the half ball

We state the norm estimate with its supremum and difference quotient
written out. This also gives a bound at every smaller interior distance,
with the same positive exponent for all admissible orders.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {α θ q H : ℝ}

theorem choose_scale {d : ℝ} (hd : 0 < d) (hs : d < 1/2) :
    ∃ k : ℕ, d < ρ^k/2 ∧ ρ^k ≤ 32*d := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt).div_const (2:ℝ)
  have h : ∃ k : ℕ, ρ^k/2 ≤ d := by
    obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds (by linarith : (0:ℝ)/2 < d))).exists
    exact ⟨k,hk.le⟩
  have h₀ : Nat.find h ≠ 0 := by
    intro e
    have h' := Nat.find_spec h
    rw [e,pow_zero] at h'
    exact hs.not_ge h'
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h₀
  have hh := Nat.find_spec h
  rw [hk,pow_succ,show ρ = 1/16 from rfl] at hh
  have ht := Nat.find_min h (show k < Nat.find h by rw [hk]; exact Nat.lt_succ_self _)
  exact ⟨k,lt_of_not_ge ht,by unfold ρ; linarith⟩

theorem interpolate (hb : ∀ z, |u z| ≤ B) (hB : 2*B ≤ H)
    (hH : 0 ≤ H) (hα : 0 < α)
    (h : ∀ k : ℕ, Range σ b C θ u x (ρ^k/2) ((ρ^α)^k*H)) (y : X) :
    |u x-u y| ≤ 32^α*H*dist x y^α := by
  have he : 32^α*H*dist x y^α = (32*dist x y)^α*H := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) dist_nonneg]; ring
  rw [he]
  by_cases hxy : x = y
  · rw [hxy,sub_self,abs_zero]
    positivity
  by_cases hd : dist x y < 1/2
  · obtain ⟨k,hk,hk'⟩ := choose_scale (dist_pos.mpr hxy) hd
    have hρ := rho_pos
    refine ((h k).oscillation (by positivity) hk).trans ?_
    apply mul_le_mul_of_nonneg_right _ hH
    rw [← Real.rpow_mul_natCast hρ.le,mul_comm,Real.rpow_natCast_mul hρ.le]
    exact Real.rpow_le_rpow (by positivity) hk' hα.le
  have hh := Real.one_le_rpow (by linarith : 1 ≤ 32*dist x y) hα.le
  exact (abs_sub _ _).trans ((show |u x|+|u y| ≤ H by linarith [hb x,hb y]).trans
    (le_mul_of_one_le_left hH hh))

theorem holder_pair (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ K > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ C : ℝ, 0 ≤ C →
      ∀ B : ℝ, ∀ u : Space n → ℝ, (∀ z, |u z| ≤ B) →
      Lower a b σ C u (ball 0 1) → Lower a b σ C (-u) (ball 0 1) →
      ∀ x ∈ ball (0:Space n) (1/2), ∀ y, |u x-u y| ≤ K*(B+C)*dist x y^α := by
  obtain ⟨θ,hθ,hsm⟩ := small_volume n ha hab hs (quota_pos n)
  obtain ⟨α,hα,hq⟩ := rate_exists n b hs hθ.1
  let D := 2+8/θ
  have hθ' := hθ.1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨α,hα,32^α*D,by positivity,?_⟩
  intro σ hσ C hC B u hb hu hv x hx y
  have hB := (abs_nonneg _).trans (hb x)
  rcases (add_nonneg hB hC).eq_or_lt with h|h
  · have hz (w : Space n) : u w = 0 :=
      abs_nonpos_iff.mp ((hb w).trans (by linarith))
    rw [hz x,hz y,sub_self,abs_zero]
    positivity
  let H := D*(B+C)
  have hH : 0 < H := mul_pos hD h
  have hB' : 2*B ≤ H := by
    unfold H D
    linarith [mul_pos (show 0 < 8/θ by positivity) h]
  have hc : C ≤ θ/8*H := by
    have he : θ/8*(8/θ) = 1 := by field_simp
    unfold H D
    rw [← mul_assoc,mul_add (θ/8) (2:ℝ),he]
    nlinarith [mul_pos (show 0 < θ/8*2 by positivity) h]
  rw [mul_assoc (32^α) D]
  exact interpolate hb hB' hH.le hα.1
    (ranges hu hv hb hsm ha hab hs hσ hC hH hθ' hB' hc hq hx) y

/-- The supremum and Hölder seminorm are bounded by constants whose
sum does not exceed S. -/
def HolderBound (α S : ℝ) (u : X → ℝ) (Ω : Set X) :=
  ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ B+D ≤ S ∧ (∀ z ∈ Ω, |u z| ≤ B) ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, |u x-u y| ≤ D * dist x y^α

theorem datum_of_bound (hu : Measurable u) (hb : ∀ z, |u z| ≤ B) : Datum u := by
  have hB := (abs_nonneg _).trans (hb 0)
  exact ⟨hu,B+1,by positivity,fun z => (hb z).trans (by linarith)⟩

-- claim: F4-t12-1@1
/-- Theorem 12.1, PDF pp. 35–36. The supremum B may be any global
bound, in particular the exact uniform norm. The tests are those of
Definition 2.2 for the operators in (3.4)–(3.5). -/
theorem interior_holder (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ K > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ C : ℝ, 0 ≤ C →
      ∀ B : ℝ, ∀ u : Space n → ℝ, Measurable u → (∀ z, |u z| ≤ B) →
      (∀ z ∈ ball (0:Space n) 1, ContinuousAt u z) →
      LowerTests (extremal a b σ) u (fun _ => C) (ball 0 1) →
      UpperTests (extremal b a σ) u (fun _ => -C) (ball 0 1) →
      HolderBound α (K*(B+C)) u (ball 0 (1/2)) := by
  obtain ⟨α,hα,K,hK,h⟩ := holder_pair n ha hab hs
  refine ⟨α,hα,K+1,by positivity,?_⟩
  intro σ hσ C hC B u hm hb hc hl hh
  have hB := (abs_nonneg _).trans (hb 0)
  have hd := datum_of_bound hm hb
  have hu := lower_of_bounded (hs.trans_le hσ.1) hσ.2 hd
    (fun _ hz => (hc _ hz).lowerSemicontinuousAt) hl
  have hv := lower_reflected (hs.trans_le hσ.1) hσ.2 hd
    (fun _ hz => (hc _ hz).upperSemicontinuousAt) hh
  exact ⟨B,K*(B+C),hB,by positivity,by linarith,fun z _ => hb z,
    fun x hx y _ => h σ hσ C hC B u hb hu hv x hx y⟩

#print axioms holder_pair
#print axioms interior_holder

end NonLocalLib.Application.F4.Weak
