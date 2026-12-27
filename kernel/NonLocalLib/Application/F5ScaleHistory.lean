module

public import NonLocalLib.Application.F5ScaleOuterTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The physical slab information retained at larger radii
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol

variable {L B : ℝ}


def size (L α r d R : ℝ) := L*d*(R/r)^(1+α)

def History (Ω E : Set X) (x : X) (α L r d : ℝ) :=
  ∀ R ≥ r, ∃ f : X, ‖f‖=1 ∧ ∃ b : ℝ, Flat E x f R b (size L α r d R) ∧
    (ball x R ⊆ Ω ∨ R ≤ size L α r d R)

theorem Flat.restrict (h : Flat E x e r c d) (hr : R ≤ r) (hd : d ≤ a) :
    Flat E x e R c a :=
  fun z hz ht => (h z hz (ht.trans_le hr)).trans hd

theorem History.other (h : History Ω E x α L r d) :
    History Ω Eᶜ x α L r d := by
  simpa only [History,Flat,edge_other] using h

theorem History.same (h : History Ω E x α L r d) (eq : edge E = edge F) :
    History Ω F x α L r d := by
  simpa only [History,Flat,eq] using h

theorem History.coeff (ha : 0 < α) (hL : 2 ≤ L)
    (hr : 0 < r) (hd : 0 < d) (hp : 0 < ρ) (hp' : ρ ≤ 1/2) (ht : 0 < R) :
    size L α r d R ≤ size L α (r*ρ) (d*shrinkage ρ) R := by
  have hh : ρ ≤ shrinkage ρ := by unfold shrinkage; nlinarith
  have hf : ρ^(1+α) ≤ shrinkage ρ :=
    (Real.rpow_le_self_of_le_one hp.le (by linarith) (by linarith : 1 ≤ 1+α)).trans hh
  have h₀ : 0 < L := by linarith
  unfold size
  rw [show R/(r*ρ)=R/r/ρ by field_simp,Real.div_rpow (by positivity) hp.le]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left hf (show 0 ≤ L*d*(R/r)^(1+α) by positivity) using 1
  ring

theorem History.next (h : History Ω E x α L r d) (ha : 0 < α) (hL : 2 ≤ L)
    (hr : 0 < r) (hd : 0 < d) (hp : 0 < ρ) (hp' : ρ ≤ 1/2)
    (hi : ball x r ⊆ Ω) (hu : ‖e‖=1) (hf : Flat E x e r c d) :
    History Ω E x α L (r*ρ) (d*shrinkage ρ) := by
  intro R hR
  have h₀ := (mul_pos hr hp).trans_le hR
  rcases le_total R r with ht|ht
  · refine ⟨e,hu,c,hf.restrict ht ?_,.inl ((ball_subset_ball ht).trans hi)⟩
    have h₁ : 1/2 ≤ shrinkage ρ := by unfold shrinkage; nlinarith
    have h₂ : 1 ≤ L*shrinkage ρ :=
      le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul hL h₁ (by norm_num) (by linarith))
    have h₃ := Real.one_le_rpow ((one_le_div (by positivity)).mpr hR) (by linarith : 0 ≤ 1+α)
    have h₄ : d ≤ L*(d*shrinkage ρ) := by linarith only [mul_le_mul_of_nonneg_right h₂ hd.le]
    exact h₄.trans (le_mul_of_one_le_right (hd.le.trans h₄) h₃)
  obtain ⟨f,hu',b,hf',hb⟩ := h R ht
  have hs := History.coeff ha hL hr hd hp hp' h₀
  exact ⟨f,hu',b,hf'.restrict le_rfl hs,hb.imp_right (fun he => he.trans hs)⟩

end NonLocalLib.Application.F5.FlatScale
