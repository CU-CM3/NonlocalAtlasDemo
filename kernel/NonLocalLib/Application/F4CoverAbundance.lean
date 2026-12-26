module

public import NonLocalLib.Application.F4CoverDeficit
public import NonLocalLib.Application.F4CoverScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, one good dyadic scale at every contact

The number of scales is chosen independently of the function and
the contact point. Shrinking the test patch far enough works even
at contacts arbitrarily close to the boundary.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

def Good (u f : X → ℝ) (L r : ℝ) (x : X) :=
  0 ≤ f x ∧ ∃ p, Touch u x p ∧ Abundant u x p (L*f x) r

theorem Touch.good (h : Touch u x p) (hu : Hyp a b σ u f) (ha : 0 < a)
    (hs : 0 < σ) (hs' : σ < 2)
    (hR : R ∈ Ioc 0 2) {N : ℕ} (hN : (radius R (4*N))^(2-σ) < R^(2-σ)/2)
    (hA : 0 < A) (hA' : 1 ≤ A*R^(2-σ))
    (hL : 0 < L) (hL' : a*L*mass n = 32*A) :
    ∃ k ≤ 4*N, Good u f L (radius R k) x := by
  obtain ⟨d,hd,hd'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds h.contact.1)
  let δ := min d (radius R (4*N)/16)
  have hT := radius_pos hR.1 (4*N)
  have hδ : 0 < δ := lt_min hd (by positivity)
  have hδ' := (closedBall_subset_closedBall (show δ ≤ d from min_le_left _ _)).trans hd'
  obtain ⟨hi,hb⟩ := h.tail_le hu hδ hδ'
  have hn := h.cost_nonneg hu ha hδ
  have hα := sub_pos.mpr hs'
  have hf := (mul_nonneg hα.le (integral_nonneg hn)).trans hb
  have hbudget : f x ≤ (A*f x) * R^(2-σ) := by
    linarith [mul_le_mul_of_nonneg_left hA' hf]
  obtain ⟨k,hk,hj⟩ := trial hR.1 hα hN (mul_nonneg hA.le hf) hi hn (hb.trans hbudget)
  have hδ'' : δ ≤ radius R k/16 := by
    exact le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (radius_le hR.1 hk) (by norm_num))
  have hkr : radius R k ≤ R := by
    simpa [radius] using (radius_le hR.1 (Nat.zero_le k))
  refine ⟨k,hk,hf,p,h,h.abundant hu ha hs hL hf
    ⟨radius_pos hR.1 k,hkr.trans hR.2⟩ ⟨hδ,hδ''⟩ hi ?_⟩
  rw [hL',mul_assoc 32 A]
  exact hj

theorem all_good (n : ℕ) [NeZero n] (ha : 0 < a) :
    ∃ L > (0:ℝ), ∀ σ ∈ Ioo (0:ℝ) 2, ∃ N : ℕ, ∀ b : ℝ,
      ∀ u f : Space n → ℝ, Hyp a b σ u f → ∀ x ∈ contacts u,
      ∃ k ≤ N, Good u f L (radius (initial n σ) k) x := by
  have hρ := (rho_bounds n).1
  have hm := mass_pos n
  let A := 2/(rho n)^2
  let L := 32*A/(a*mass n)
  have hA : 0 < A := by unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  have hL' : a*L*mass n = 32*A := by unfold L; field_simp
  refine ⟨L,hL,?_⟩
  intro σ hσ
  obtain ⟨hR,hR'⟩ := initial_bounds n hσ.1 hσ.2
  have hA' : 1 ≤ A*initial n σ^(2-σ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hR' hA.le)
    unfold A
    exact le_of_eq (by field_simp)
  obtain ⟨N,hN⟩ := cutoff_index hR.1 (sub_pos.mpr hσ.2)
  refine ⟨4*N,?_⟩
  intro b u f hu x hx
  obtain ⟨p,hp⟩ := hu.touch hx
  exact hp.good hu ha hσ.1 hσ.2 ⟨hR.1,hR.2.trans (by norm_num)⟩ hN hA hA' hL hL'

#print axioms all_good

end NonLocalLib.Application.F4.ABP
