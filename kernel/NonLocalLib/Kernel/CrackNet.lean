module

public import NonLocalLib.Kernel.CrackResolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Total boundedness of a displacement sequence at first-order scatter -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


open Module

theorem finite_samples {κ P : ℝ} (reg : Regular univ U κ)
    {w : ℕ → Body d → ℝ} (hw : ∀ n, Field U (w n) M)
    {X : Type*} [MetricSpace X] [CompleteSpace X] (v : ℕ → X)
    (hd : ∀ i j, dist (v i) (v j) = dist (hw i).square.asLp (hw j).square.asLp)
    (coarse : ∀ r ∈ Ioc (0:ℝ) 1, ∀ᶠ n in atTop,
      scatter univ (w n) r ≤ P * r^(finrank ℝ (Body d) + 1)) :
    IsCompact (closure (range v)) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply totallyBounded_iff.mpr
  intro ε hε
  have idlim : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun t => 8*P/κ*t + 4*volume.real U*t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (idlim.const_mul (8*P/κ)).add ((idlim.pow 2).const_mul (4*volume.real U))
  have unit : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r, hr, small⟩ := (unit.and
    (lim.eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  obtain ⟨N, large⟩ := eventually_atTop.1 (coarse r hr)
  obtain ⟨T, centers, finite, cover⟩ := finite_approx_of_totallyBounded
    (reg.bounded.isCompact_closure.totallyBounded.subset subset_closure) _ (half_pos hr.1)
  let : Fintype T := finite.fintype
  let F (n : ℕ) (i : T) := ∫ x in tests univ r i.val, w n x
  let bound (i : T) := M * volume.real (tests univ r i.val)
  have bounded : TotallyBounded (F '' Ici N) := by
    apply (isCompact_univ_pi (s := fun i => Icc (-(bound i)) (bound i))
      (fun _ => isCompact_Icc)).totallyBounded.subset
    rintro _ ⟨n, _, rfl⟩ i _
    exact abs_le.mp ((hw n).sample r i.val)
  let η := r * (κ * r ^ finrank ℝ (Body d))
  have pos : 0 < η := mul_pos hr.1 (mul_pos reg.pos (pow_pos hr.1 _))
  obtain ⟨Y, sub, fin, net⟩ := finite_approx_of_totallyBounded bounded _ pos
  have reps : ∀ y : Y, ∃ n, N ≤ n ∧ F n = y.val := fun y => sub y.property
  choose n hn eq using reps
  have : Finite Y := fin.to_subtype
  refine ⟨v '' (Iio N ∪ range n), ((finite_Iio N).union (finite_range _)).image v, ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases early : j < N
  · exact mem_iUnion₂.mpr ⟨v j, mem_image_of_mem _ (Or.inl early), mem_ball_self hε⟩
  have late := le_of_not_gt early
  obtain ⟨y, hy, close⟩ := mem_iUnion₂.mp (net (mem_image_of_mem _ late))
  let i : Y := ⟨y, hy⟩
  refine mem_iUnion₂.mpr ⟨v (n i), mem_image_of_mem _ (Or.inr (mem_range_self _)), ?_⟩
  have meet : dist (F j) (F (n i)) < η := by rw [eq]; exact close
  have near (y : (Body d)) (hy : y ∈ T) : |(∫ x in tests univ r y, w j x) -
      ∫ x in tests univ r y, w (n i) x| ≤ η := by
    simpa only [Real.dist_eq] using ((dist_pi_lt_iff pos).mp meet ⟨y, hy⟩).le
  rw [mem_ball,hd]
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  exact (at_resolution reg hr centers cover (hw j) (hw (n i))
    near (large j late) (large _ (hn i))).trans_lt small

#print axioms finite_samples
end NonLocalLib.Kernel.FractureScale
