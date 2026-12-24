module

public import NonLocalLib.Application.N7ConditionForm
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# N7 · Mesh-uniform P1 estimates

Du and Yin, arXiv:1902.08965v1 (2019), §3 and Theorem 4.5 on p. 13.
https://arxiv.org/pdf/1902.08965v1

The shape and quasi-uniformity parameter b means that each cell contains
a Euclidean ball of radius b times the largest diameter h. For the lower
estimate, contract this ball towards a largest nodal value on the cell.
The contracted balls have disjoint interiors. For the upper estimate,
charge the square on each cell to its largest vertex within distance h.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N7.FixedKernel
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

variable {d : ℕ} {R δ γ : ℝ}

variable {J T : Type*} [DecidableEq J] {b h : ℝ}

def cell (x : J → Space d) (s : Finset J) : Set (Space d) :=
  convexHull ℝ (x '' (s : Set J))

/-- P1 nodal elements on the interior triangulation, with all interior
and boundary nodes free. The shape functions are extended by zero outside
the union of the cells and may therefore jump across its boundary. -/
structure Mesh (d : ℕ) (J T : Type*) [DecidableEq J] (R b h : ℝ) where
  node : J → Space d
  vertices : T → Finset J
  basis : J → Space d → ℝ
  step : 0 < h
  nonempty : ∀ t, (vertices t).Nonempty
  simplex : ∀ t, (vertices t).card = d + 1
  covered : ∀ j, ∃ t, j ∈ vertices t
  bounded : ∀ t, ∀ x ∈ cell node (vertices t), ‖x‖ ≤ R
  diameter : ∀ t, ∀ x ∈ cell node (vertices t), ∀ y ∈ cell node (vertices t), dist x y ≤ h
  inball : ∀ t, ∃ c, ball c (b * h) ⊆ cell node (vertices t)
  separate : ∀ t u, t ≠ u →
    Disjoint (interior (cell node (vertices t))) (interior (cell node (vertices u)))
  measurable : ∀ j, Measurable (basis j)
  nodal : ∀ i j, basis i (node j) = if i = j then 1 else 0
  affine : ∀ t i, ∀ x ∈ cell node (vertices t), ∀ y ∈ cell node (vertices t),
    ∀ a b' : ℝ, 0 ≤ a → 0 ≤ b' → a + b' = 1 →
      basis i (a • x + b' • y) = a * basis i x + b' * basis i y
  zero : ∀ i x, (∀ t, x ∉ cell node (vertices t)) → basis i x = 0

variable (m : Mesh d J T R b h)

def region : Set (Space d) := ⋃ t, cell m.node (m.vertices t)

lemma node_in {t : T} {j : J} (hj : j ∈ m.vertices t) :
    m.node j ∈ cell m.node (m.vertices t) :=
  subset_convexHull ℝ _ ⟨j, hj, rfl⟩

lemma convex_cell (t : T) : Convex ℝ (cell m.node (m.vertices t)) :=
  convex_convexHull _ _

lemma basis_outside (i : J) : ∀ x ∉ region m, m.basis i x = 0 := by
  intro x hx
  exact m.zero i x (fun t ht => hx (mem_iUnion.mpr ⟨t,ht⟩))

variable [Fintype J]

/-- The assembly map on real Euclidean nodal coordinates. -/
def assemble : EuclideanSpace ℝ J →ₗ[ℝ] (Space d → ℝ) where
  toFun v x := ∑ i, v i * m.basis i x
  map_add' v w := by
    funext x
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' a v := by
    funext x
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Pi.smul_apply]

lemma assemble_apply (v : EuclideanSpace ℝ J) (x : Space d) :
    assemble m v x = ∑ i, v i * m.basis i x := rfl

lemma assemble_nodal (v : EuclideanSpace ℝ J) (j : J) :
    assemble m v (m.node j) = v j := by
  simp [assemble_apply, m.nodal]

lemma assemble_affine (v : EuclideanSpace ℝ J) (t : T)
    (x : Space d) (hx : x ∈ cell m.node (m.vertices t)) (y : Space d)
    (hy : y ∈ cell m.node (m.vertices t)) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : a+c = 1) :
    assemble m v (a • x + c • y) = a * assemble m v x + c * assemble m v y := by
  simp only [assemble_apply, fun i => m.affine t i x hx y hy a c ha hc he,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma assemble_outside (v : EuclideanSpace ℝ J) (x : Space d)
    (hx : ∀ t, x ∉ cell m.node (m.vertices t)) : assemble m v x = 0 := by
  simp only [assemble_apply, fun i => m.zero i x hx, mul_zero, Finset.sum_const_zero]

lemma assemble_on_cell (v : EuclideanSpace ℝ J) (t : T)
    {M : ℝ} (hv : ∀ j ∈ m.vertices t, |v j| ≤ M)
    (x : Space d) (hx : x ∈ cell m.node (m.vertices t)) :
    |assemble m v x| ≤ M := by
  let S := {y : Space d | y ∈ cell m.node (m.vertices t) ∧ |assemble m v y| ≤ M}
  have hcv : Convex ℝ S := by
    intro y hy z hz a c ha hc he
    refine ⟨convex_cell m t hy.1 hz.1 ha hc he, ?_⟩
    rw [assemble_affine m v t y hy.1 z hz.1 ha hc he]
    calc
      _ ≤ |a * assemble m v y| + |c * assemble m v z| := abs_add_le _ _
      _ ≤ a * M + c * M := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
        exact add_le_add (mul_le_mul_of_nonneg_left hy.2 ha) (mul_le_mul_of_nonneg_left hz.2 hc)
      _ = M := by rw [← add_mul, he, one_mul]
  have hn : m.node '' (m.vertices t : Set J) ⊆ S := by
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨node_in m hj, ?_⟩
    rw [assemble_nodal]
    exact hv j hj
  exact (convexHull_min hn hcv hx).2

lemma assemble_field (v : EuclideanSpace ℝ J) : Field R (assemble m v) := by
  constructor
  · change Measurable (fun x => ∑ i, v i * m.basis i x)
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (m.measurable i)
  · refine ⟨∑ i, |v i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun x => ?_⟩
    by_cases hx : ∃ t, x ∈ cell m.node (m.vertices t)
    · obtain ⟨t, ht⟩ := hx
      refine assemble_on_cell m v t (fun j _ => ?_) x ht
      exact Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    · rw [assemble_outside m v x (not_exists.mp hx), abs_zero]
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  · intro x hx
    exact assemble_outside m v x fun t ht => (m.bounded t x ht).not_gt hx

/-- Scaling of Lebesgue volume in the physical dimension. -/
def unitVolume (d : ℕ) : ℝ := volume.real (ball (0 : Space d) 1)

lemma unitVolume_pos : 0 < unitVolume d := volume_pos _ one_pos

lemma ball_volume (x : Space d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * unitVolume d := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  rfl

omit [DecidableEq J] in
lemma nodal_sum (v : EuclideanSpace ℝ J) : ∑ j, v j ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

def cap (m : Mesh d J T R b h) (v : EuclideanSpace ℝ J) (i : J) :=
  (ball (m.node i) (2 * h)).indicator fun _ => v i ^ 2

omit [Fintype J] in
lemma cap_integrable (v : EuclideanSpace ℝ J) (i : J) :
    Integrable (cap m v i) :=
  (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)

omit [Fintype J] in
lemma cap_integral (v : EuclideanSpace ℝ J) (i : J) :
    (∫ x, cap m v i x) = (2 : ℝ) ^ d * unitVolume d * h ^ d * v i ^ 2 := by
  have hh := m.step
  rw [cap, integral_indicator measurableSet_ball, setIntegral_const,
    smul_eq_mul, ball_volume _ (by positivity), mul_pow]
  ring

lemma cap_bound (v : EuclideanSpace ℝ J) (x : Space d) :
    (assemble m v x) ^ 2 ≤ ∑ i, cap m v i x := by
  have hn (i : J) (_ : i ∈ Finset.univ) : 0 ≤ cap m v i x := by
    unfold cap
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_cases hx : ∃ t, x ∈ cell m.node (m.vertices t)
  · obtain ⟨t, ht⟩ := hx
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (m.vertices t) (fun i => |v i|) (m.nonempty t)
    have he : x ∈ ball (m.node j) (2 * h) := by
      rw [mem_ball]
      exact (m.diameter t x ht _ (node_in m hj)).trans_lt (by linarith [m.step])
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ j))
    rw [cap, Set.indicator_of_mem he]
    exact sq_le_sq.mpr (assemble_on_cell m v t hmax x ht)
  · rw [assemble_outside m v x (not_exists.mp hx), zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg hn

theorem nodal_upper (v : EuclideanSpace ℝ J) :
    massSq (assemble m v) ≤ (2 : ℝ) ^ d * unitVolume d * h ^ d * ‖v‖ ^ 2 := by
  have hi (j : J) (_ : j ∈ Finset.univ) := cap_integrable m v j
  refine (integral_mono (assemble_field m v).square (integrable_finsetSum _ hi)
    (cap_bound m v)).trans_eq ?_
  rw [integral_finsetSum _ hi, ← nodal_sum v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => cap_integral m v i

/-- Inside the ball contracted by one quarter towards a largest vertex,
the magnitude stays at least half that largest nodal magnitude. -/
lemma contracted (v : EuclideanSpace ℝ J) (t : T) :
    ∃ p : Space d, ball p (b / 4 * h) ⊆ interior (cell m.node (m.vertices t)) ∧
      ∀ x ∈ ball p (b / 4 * h), (∑ i ∈ m.vertices t, v i ^ 2) ≤
        4 * (d + 1 : ℝ) * (assemble m v x) ^ 2 := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (m.vertices t) (fun i => |v i|) (m.nonempty t)
  obtain ⟨c, hc⟩ := m.inball t
  let p := (3/4 : ℝ) • m.node j + (1/4 : ℝ) • c
  have hp (x : Space d) (hx : x ∈ ball p (b/4 * h)) :
      ∃ y ∈ cell m.node (m.vertices t),
        x = (3/4 : ℝ) • m.node j + (1/4 : ℝ) • y := by
    let y := (4 : ℝ) • (x - p) + c
    refine ⟨y, hc ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm] at hx ⊢
      unfold y
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    · unfold y p
      module
  refine ⟨p, interior_maximal ?_ isOpen_ball, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hp x hx
    exact convex_cell m t (node_in m hj) hy (by norm_num) (by norm_num) (by norm_num)
  · intro x hx
    obtain ⟨y, hy, he⟩ := hp x hx
    have hm := assemble_on_cell m v t hmax y hy
    have hv : v j ^ 2 ≤ 4 * (assemble m v x) ^ 2 := by
      rw [he, assemble_affine m v t _ (node_in m hj) y hy (by norm_num) (by norm_num)
        (by norm_num), assemble_nodal]
      have hb := sq_le_sq.mpr hm
      nlinarith [sq_nonneg (v j + assemble m v y)]
    have ht := Finset.sum_le_card_nsmul (m.vertices t) (fun i => v i ^ 2)
      (4 * (assemble m v x) ^ 2) (fun i hi => (sq_le_sq.mpr (hmax i hi)).trans hv)
    rw [m.simplex, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at ht
    exact ht.trans_eq (by ring)

variable [Fintype T]

omit [Fintype J] in
lemma region_measurable : MeasurableSet (region m) := by
  apply MeasurableSet.iUnion
  intro t
  exact (((m.vertices t).finite_toSet.image m.node).isClosed_convexHull ℝ).measurableSet

lemma count_nodal (v : EuclideanSpace ℝ J) :
    ‖v‖ ^ 2 ≤ ∑ t : T, ∑ j ∈ m.vertices t, v j ^ 2 := by
  have hs (j : J) : v j ^ 2 ≤ ∑ t, if j ∈ m.vertices t then v j ^ 2 else 0 := by
    obtain ⟨t, ht⟩ := m.covered j
    simpa only [ite_eq_left ht] using (Finset.single_le_sum
      (f := fun u => if j ∈ m.vertices u then v j ^ 2 else 0)
      (fun _ _ => by split <;> positivity) (Finset.mem_univ t))
  rw [← nodal_sum v]
  refine (Finset.sum_le_sum (fun j _ => hs j)).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_mem, Finset.univ_inter]

/-- Lower nodal norm without any incidence bound assumed on the mesh.
Disjoint contracted balls replace the reference-element mass matrix. -/
theorem nodal_lower (hb : 0 < b) (v : EuclideanSpace ℝ J) :
    ((b/4) ^ d * unitVolume d / (4 * (d+1 : ℝ))) * h ^ d * ‖v‖ ^ 2 ≤
      massSq (assemble m v) := by
  choose p hp hle using contracted m v
  let U (t : T) := ball (p t) (b/4 * h)
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro t u htu
    exact (m.separate t u htu).mono (hp t) (hp u)
  have hI := (assemble_field m v).square
  have hJ (t : T) : IntegrableOn (fun x => (assemble m v x) ^ 2) (U t) volume :=
    hI.integrableOn
  have hh := m.step
  have hball (t : T) :
      (b/4) ^ d * unitVolume d * h ^ d * (∑ j ∈ m.vertices t, v j ^ 2) ≤
        4 * (d+1 : ℝ) * ∫ x in U t, (assemble m v x) ^ 2 := by
    have hi := setIntegral_mono_on (s := U t)
      (f := fun _ => ∑ j ∈ m.vertices t, v j ^ 2)
      (integrableOn_const measure_ball_lt_top.ne)
      ((hJ t).const_mul (4 * (d+1 : ℝ))) measurableSet_ball (hle t)
    rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hi
    unfold U at hi ⊢
    rw [ball_volume _ (by positivity), mul_pow] at hi
    exact le_trans (le_of_eq (by ring)) hi
  have hv := unitVolume_pos (d := d)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (massSq _)]
  calc
    _ ≤ (b/4) ^ d * unitVolume d * h ^ d * (∑ t : T, ∑ j ∈ m.vertices t, v j ^ 2) :=
      mul_le_mul_of_nonneg_left (count_nodal m v) (by positivity)
    _ ≤ 4 * (d+1 : ℝ) * ∑ t, ∫ x in U t, (assemble m v x) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => hball t
    _ ≤ _ := by
      rw [← integral_iUnion_fintype (fun _ => measurableSet_ball) hd hJ]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hI (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)

#print axioms assemble_field
#print axioms nodal_upper
#print axioms nodal_lower

end NonLocalLib.Application.N7.FixedKernel
