module

public import NonLocalLib.Application.P19Steps
public import NonLocalLib.Application.P19Translation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.P19.Steps

/-!
# P19 · Costs along a fixed direction

Bond coordinates are direction ξ and base point x. The normalized
measure is the radial law J(|ξ|) dξ / ωd times dx. The displacement is
extended by zero. Reversing a bond exchanges the two endpoints.
-/

variable {d : ℕ} {D : Set (Space d)}

abbrev Pair (d : ℕ) := Space d × Space d

def move (h : ℝ) (z : Pair d) : Pair d := (z.1,z.2 + h • z.1)
def flip (h : ℝ) (z : Pair d) : Pair d := (-z.1,z.2 + h • z.1)
def e (ξ : Space d) := ‖ξ‖⁻¹ • ξ

def projection (u : Field D) (z : Pair d) : ℝ :=
  ⟪D.indicator u z.2,e z.1⟫

def cost (p : Law) (h : ℝ) (u : Field D) (z : Pair d) :=
  p.f ((projection u (move h z) - projection u z)^2 / (h * ‖z.1‖))

def body (p : Law) (h : ℝ) (u : Field D) (z : Pair d) :=
  D.indicator (fun _ => cost p h u z) z.2

theorem flip_cost (p : Law) (h : ℝ) (u : Field D) (z : Pair d) :
    cost p h u (flip h z) = cost p h u z := by
  unfold cost projection e
  simp only [move,flip,norm_neg,smul_neg,add_neg_cancel_right,inner_neg_right,neg_sub_neg]

theorem positive (p : Law) {h : ℝ} (hp : 0 < h) (u : Field D) (z : Pair d) :
    0 ≤ cost p h u z := p.nonneg (div_nonneg (sq_nonneg _) (by positivity))

theorem both_sides (p : Law) {h : ℝ} (hp : 0 < h) (u : Field D) (z : Pair d) :
    cost p h u z ≤ body p h u z + body p h u (flip h z) := by
  unfold body
  by_cases x : z.2 ∈ D
  · rw [indicator_of_mem x]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => positive p hp _ _) _)
  rw [indicator_of_notMem x,zero_add]
  by_cases y : (flip h z).2 ∈ D
  · rw [indicator_of_mem y,flip_cost]
  rw [indicator_of_notMem y]
  change z.2 + h • z.1 ∉ D at y
  simp only [cost,projection,move,indicator_of_notMem x,indicator_of_notMem y,
    inner_zero_left,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div,p.zero,le_refl]

structure Bonds (σ : Measure (Pair d)) : Prop where
  size : ∀ᵐ z ∂σ, 0 < ‖z.1‖ ∧ ‖z.1‖ ≤ 1
  translate : ∀ h, MeasurePreserving (move h) σ σ
  reverse : ∀ h, MeasurePreserving (flip h) σ σ

variable {σ : Measure (Pair d)} (A : Bonds σ)

theorem invariant {g : Pair d → ℝ} {T : Pair d → Pair d}
    (j : Integrable g σ) (m : MeasurePreserving T σ σ) :
    (∫ z, g (T z) ∂σ) = ∫ z, g z ∂σ := by
  have i : Integrable g (Measure.map T σ) := m.map_eq.symm ▸ j
  exact (integral_map m.measurable.aemeasurable i.aestronglyMeasurable).symm.trans
    (by rw [m.map_eq])

include A

theorem Bonds.full (p : Law) {h : ℝ} (hp : 0 < h) (u : Field D)
    (i : Integrable (cost p h u) σ) (j : Integrable (body p h u) σ) :
    (∫ z, cost p h u z ∂σ) ≤ 2 * ∫ z, body p h u z ∂σ := by
  have jr := (A.reverse h).integrable_comp_of_integrable j
  refine (integral_mono i (j.add jr) (both_sides p hp u)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add j jr]
  change (∫ z, body p h u z ∂σ) + (∫ z, body p h u (flip h z) ∂σ) = _
  rw [invariant j (A.reverse h),two_mul]

theorem Bonds.subdivide (p : Law) {h : ℝ} (hp : 0 < h) (u : Field D)
    (i : Integrable (cost p h u) σ) {m : ℕ} (hm : 0 < m) :
    (∫ z, cost p (m*h) u z ∂σ) ≤ m * ∫ z, cost p h u z ∂σ := by
  let g (r : ℕ) := cost p h u ∘ move ((r:ℝ)*h)
  have q (r : ℕ) : Integrable (g r) σ := (A.translate _).integrable_comp_of_integrable i
  have b : ∀ᵐ z ∂σ, cost p (m*h) u z ≤ ∑ r ∈ Finset.range m, g r z := by
    filter_upwards [A.size] with z hz
    let v := fun r : ℕ => projection u (move ((r:ℝ)*h) z)
    have e (r : ℕ) : g r z = p.f ((v (r+1) - v r)^2 / (h * ‖z.1‖)) := by
      have l : move h (move ((r:ℝ)*h) z) = move (((r+1:ℕ):ℝ)*h) z := by
        simp only [move,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_smul,add_assoc]
      unfold g
      rw [Function.comp_apply,cost,l]
      rfl
    simp_rw [e]
    have c := p.chain v hm (mul_pos hp hz.1)
    have o : v 0 = projection u z := by simp [v,move]
    rw [o,← mul_assoc] at c
    exact c
  refine (integral_mono_of_nonneg (Eventually.of_forall (positive p (by positivity) u))
    (integrable_finsetSum _ (fun r _ => q r)) b).trans_eq ?_
  rw [integral_finsetSum _ (fun r _ => q r)]
  have e (r : ℕ) : (∫ z, g r z ∂σ) = ∫ z, cost p h u z ∂σ := invariant i (A.translate _)
  simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem Bonds.fixedCost (p : Law) {k n : ℕ} (e : k ≤ n) (u : Field D) {C : ℝ}
    (i : Integrable (cost p (step n) u) σ) (j : Integrable (body p (step n) u) σ)
    (bound : (∫ z, body p (step n) u z ∂σ) / step n ≤ C) :
    (∫ z, cost p (smoothScale k) u z ∂σ) ≤ 2 * smoothScale k * C := by
  obtain ⟨m,mp,eq⟩ := multiple e
  rw [eq]
  have q := (div_le_iff₀ (step_pos n)).mp bound
  refine (A.subdivide p (step_pos n) u i mp).trans ?_
  have f := A.full p (step_pos n) u i j
  exact (mul_le_mul_of_nonneg_left
    (f.trans (mul_le_mul_of_nonneg_left q (by norm_num))) (Nat.cast_nonneg m)).trans_eq (by ring)

#print axioms Bonds.fixedCost

end NonLocalLib.Application.P19.Steps
end
