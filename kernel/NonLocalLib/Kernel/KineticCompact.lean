module
public import NonLocalLib.Kernel.TrajectoryCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common subsequence from the kinematic identity and a kinetic cap
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H]
  {u w : ℕ → ℝ → H} {L dL : ℝ → H} {P : ℕ → ℝ → ℝ}
  {T R B C D : ℝ}

theorem kinetic_compact [NormedSpace ℝ H] [CompleteSpace H]
    (hd : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u n) (w n t) (Icc 0 T) t)
    (hc : 0 ≤ C) (hv : ∀ n, ∀ t ∈ Icc 0 T, ‖w n t‖^2/2 ≤ C)
    (hp : ∀ t ∈ Icc 0 T, IsCompact (closure (range (fun n => u n t)))) :
    ∃ (z : ℝ → H) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn z (Icc 0 T) ∧
      TendstoUniformlyOn (u ∘ φ) z atTop (Icc 0 T) := by
  classical
  let I := Icc (0 : ℝ) T
  let f : ℕ → C(I, H) := fun n =>
    ⟨I.domRestrict (u n), (show ContinuousOn (u n) I from
      fun t ht => (hd n t ht).continuousWithinAt).domRestrict⟩
  let K := Real.sqrt (2*C)
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ I) : ‖w n t‖ ≤ K :=
    (Real.le_sqrt (norm_nonneg _) (by positivity : 0 ≤ 2*C)).mpr (by linarith [hv n t ht])
  have hl (n : ℕ) : LipschitzWith (⟨K,Real.sqrt_nonneg _⟩ : ℝ≥0) (f n) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq]
    exact (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hd n) (hb n) t.property s.property
  obtain ⟨v,φ,hφ,h⟩ := uniform_subsequence f _ hl (fun t => hp t t.property)
  let z := fun t => if ht : t ∈ I then v ⟨t, ht⟩ else 0
  have hz : I.domRestrict z = ⇑v := by
    funext t
    change z t = v t
    simp [z, t.property]
  have hcont : ContinuousOn z I := by
    rw [continuousOn_iff_continuous_domRestrict, hz]
    exact v.continuous
  refine ⟨z,φ,hφ,hcont,?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  change TendstoUniformly (fun n t => f (φ n) t) (I.domRestrict z) atTop
  rw [hz]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp h

#print axioms kinetic_compact

end NonLocalLib.Kernel.Trajectory
