module

public import NonLocalLib.Application.N11RatioAttained
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — a shared lower test for the unscaled and diagonally scaled ratios

In either normalization the diagonal quadratic form of a vector is at
most the spectral ratio times its energy. For the scaled problem use
the vector multiplied by the square root of the diagonal.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.FiniteRayleigh

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Module.End ℝ E}

theorem Attains.one_le (h : Attains A) : 1 ≤ spectralRatio A := by
  obtain ⟨a,b,hp,ha,hb,he⟩ := h
  rw [he,le_div_iff₀ hp,one_mul]
  exact ha.2 hb.1

theorem ratio_test [FiniteDimensional ℝ E] [Nontrivial E] (hA : A.IsSymmetric)
    (h : Attains A) (v : E) {x : ℝ}
    (ht : ∀ b : ℝ, (∀ w : E, ⟪A w,w⟫ ≤ b * ‖w‖^2) → x ≤ b * ‖v‖^2) :
    x ≤ spectralRatio A * ⟪A v,v⟫ := by
  obtain ⟨a,ha,b,hb,hv⟩ := attained hA
  obtain ⟨_,_,hp,h₁,_,_⟩ := h
  have hpa := hp.trans_le (h₁.2 ha)
  obtain ⟨hm,_,he⟩ := ratio_extremes ha hb hpa hv
  have hpb := hpa.trans_le (hm.2 hb)
  rw [he]
  apply (ht b (fun w => (hv w).2)).trans
  calc
    _ = b/a * (a*‖v‖^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hv v).1 (div_pos hpb hpa).le

end

variable {d : ℕ} {ι : Type*} [Fintype ι] {t c : ℝ} {φ : ι → Space d → ℝ}

def unitNode (i : ι) : Coeff ι := EuclideanSpace.single i 1

theorem unit_test (i : ι) :
    ⟪stiffness t c φ (unitNode i),unitNode i⟫ = entry t c φ i i ∧ ‖unitNode i‖^2 = 1 := by
  rw [PiLp.inner_apply,euclidean_sq]
  change (∑ j, ⟪∑ k, entry t c φ j k * unitNode i k,unitNode i j⟫) = _ ∧ _
  simp [unitNode,EuclideanSpace.single,PiLp.single_apply]

def rootVector (t c : ℝ) (φ : ι → Space d → ℝ) (v : Coeff ι) : Coeff ι :=
  WithLp.toLp 2 (fun i => √(entry t c φ i i) * v i)

theorem root_test (hd : ∀ i, 0 < entry t c φ i i) (v : Coeff ι) :
    ⟪symmetricStiffness t c φ (rootVector t c φ v),rootVector t c φ v⟫ =
      ⟪stiffness t c φ v,v⟫ ∧
    ‖rootVector t c φ v‖^2 = ∑ i, (v i)^2 * entry t c φ i i := by
  have e : inverseRoot t c φ (rootVector t c φ v) = v := by
    ext i
    exact mul_div_cancel_left₀ (v i) (Real.sqrt_pos.mpr (hd i)).ne'
  constructor
  · simp only [symmetricStiffness,LinearMap.comp_apply,symmetric_pair,e]
  rw [euclidean_sq]
  refine sum_congr rfl fun i _ => ?_
  change (√(entry t c φ i i) * v i)^2 = _
  rw [mul_pow,sq_sqrt (hd i).le,mul_comm]

variable [Nonempty ι]

theorem plain_test (ha : Attains (stiffness t c φ)) (v : Coeff ι) :
    (∑ i, (v i)^2 * entry t c φ i i) ≤
      spectralRatio (stiffness t c φ) * ⟪stiffness t c φ v,v⟫ := by
  refine ratio_test stiffness_symm ha v (fun b hb => ?_)
  rw [euclidean_sq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := hb (unitNode i)
  obtain ⟨e,f⟩ := unit_test (t:=t) (c:=c) (φ:=φ) i
  rw [e,f,mul_one] at hi
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

theorem scaled_test (ha : Attains (symmetricStiffness t c φ)) (hd : ∀ i, 0 < entry t c φ i i)
    (v : Coeff ι) : (∑ i, (v i)^2 * entry t c φ i i) ≤
      spectralRatio (symmetricStiffness t c φ) * ⟪stiffness t c φ v,v⟫ := by
  rw [← (root_test hd v).1,← (root_test hd v).2]
  refine ratio_test scaled_symm ha _ (fun b hb => le_mul_of_one_le_left (sq_nonneg _) ?_)
  let i := Classical.arbitrary ι
  have hi := hb (rootVector t c φ (unitNode i))
  rw [(root_test hd _).1,(root_test hd _).2,(unit_test i).1] at hi
  have he : (∑ j, (unitNode i j)^2 * entry t c φ j j) = entry t c φ i i := by
    simp [unitNode,EuclideanSpace.single,PiLp.single_apply]
  rw [he] at hi
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (hd i)

#print axioms ratio_test
#print axioms plain_test
#print axioms scaled_test

end NonLocalLib.Application.N11.Critical.Triangulation
