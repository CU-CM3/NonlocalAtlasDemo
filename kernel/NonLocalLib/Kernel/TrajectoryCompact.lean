module

public import NonLocalLib.Kernel.Trajectory
public import NonLocalLib.Kernel.Gamma
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Compact trajectories and the energy lower bound

Spatial relative compactness is required at each time. Compact sets may
vary with time. The common Lipschitz constant follows from the kinetic
energy, and one subsequence then works simultaneously for all times.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal UniformConvergence

namespace NonLocalLib.Kernel.Trajectory

section Compact

variable {X H : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace H] [CompleteSpace H]

theorem uniform_subsequence (f : ℕ → C(X, H)) (K : ℝ≥0)
    (hk : ∀ n, LipschitzWith K (f n))
    (hp : ∀ t, IsCompact (closure (range (fun n => f n t)))) :
    ∃ u : C(X, H), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 u) := by
  let S := range f
  let F : C(X, H) → X → H := fun g => g
  have : T2Space (X →ᵤ[{s | IsCompact s}] H) :=
    UniformOnFun.t2Space_of_covering
      (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have he : Equicontinuous (F ∘ ((↑) : S → C(X,H))) := by
    refine (LipschitzWith.uniformEquicontinuous _ K ?_).equicontinuous
    rintro ⟨_, n, rfl⟩
    exact hk n
  have hc : IsCompact (closure S) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := F)
      (𝔖 := {s | IsCompact s}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun s _ => he.equicontinuousOn s) ?_
    intro s _ t _
    refine ⟨_, hp t, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact subset_closure (mem_range_self n)
  obtain ⟨u, _, φ, hφ, hu⟩ := hc.tendsto_subseq (x := f)
    (fun n => subset_closure (mem_range_self n))
  exact ⟨u, φ, hφ, hu⟩

end Compact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ρ T C : ℝ} {b : ℝ → H} {p : ℕ → H → ℝ} {x w y q : ℕ → ℝ → H}

/-- The interval limit is extended by zero off the interval. -/
theorem compact_motion (hρ : 0 < ρ)
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C)
    (hp : ∀ t ∈ Icc 0 T, IsCompact (closure (range fun i => x i t))) :
    ∃ (u : ℝ → H) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn u (Icc 0 T) ∧
      TendstoUniformlyOn (x ∘ φ) u atTop (Icc 0 T) := by
  classical
  let I := Icc (0 : ℝ) T
  let f : ℕ → C(I, H) := fun n =>
    ⟨I.domRestrict (x n), (show ContinuousOn (x n) I from
      fun t ht => ((hm n).velocity t ht).continuousWithinAt).domRestrict⟩
  obtain ⟨K, hK, hk⟩ := uniform_time hρ hm he
  have hl (n : ℕ) : LipschitzWith (⟨K, hK.le⟩ : ℝ≥0) (f n) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
    exact hk n t t.property s s.property
  obtain ⟨v, φ, hφ, hv⟩ := uniform_subsequence f _ hl (fun t => hp t t.property)
  let u := fun t => if ht : t ∈ I then v ⟨t, ht⟩ else 0
  have hu : I.domRestrict u = ⇑v := by
    funext t
    change u t = v t
    simp [u, t.property]
  have hc : ContinuousOn u I := by
    rw [continuousOn_iff_continuous_domRestrict, hu]
    exact v.continuous
  refine ⟨u, φ, hφ, hc, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  change TendstoUniformly (fun n t => f (φ n) t) (I.domRestrict u) atTop
  rw [hu]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hv

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem potential_bound (hρ : 0 < ρ)
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C)
    {G : H → ℝ≥0∞} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {u : ℝ → H} (hu : TendstoUniformlyOn (x ∘ φ) u atTop (Icc 0 T))
    (hl : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (z : ℕ → H) (a : H),
      Tendsto z atTop (𝓝 a) →
        G a ≤ liminf (fun n => ENNReal.ofReal (p (σ n) (z n))) atTop)
    {t : ℝ} (ht : t ∈ Icc 0 T) : G (u t) ≤ ENNReal.ofReal C := by
  refine (hl φ hφ _ _ (hu.tendsto_at ht)).trans ?_
  have h : ∀ᶠ n in atTop, ENNReal.ofReal (p (φ n) (x (φ n) t)) ≤ ENNReal.ofReal C :=
    Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal
      ((le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he (φ n) t ht))
  simpa only [liminf_const, Function.comp_apply] using! (liminf_le_liminf h)

/-- Closed state constraints, displacement data and the quantitative
temporal estimate survive in the limit. -/
theorem compact_data (hρ : 0 < ρ) (hT : 0 ≤ T) {x₀ : H}
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C)
    (hp : ∀ t ∈ Icc 0 T, IsCompact (closure (range fun i => x i t)))
    (h₀ : ∀ i, x i 0 = x₀) {S : Set H} (hc : IsClosed S)
    (hs : ∀ i, ∀ t ∈ Icc 0 T, x i t ∈ S) :
    ∃ (u : ℝ → H) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn u (Icc 0 T) ∧
      TendstoUniformlyOn (x ∘ φ) u atTop (Icc 0 T) ∧ u 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, u t ∈ S) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖u t - u s‖ ≤ √(2 * C / ρ) * |t - s| := by
  obtain ⟨u, φ, hφ, hu, ht⟩ := compact_motion hρ hm he hp
  refine ⟨u, φ, hφ, hu, ht, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (ht.tendsto_at (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩))
    simpa only [Function.comp_apply, h₀] using! (tendsto_const_nhds (x := x₀) (f := atTop (α := ℕ)))
  · intro t h
    exact hc.mem_of_tendsto (ht.tendsto_at h) (Eventually.of_forall fun n => hs (φ n) t h)
  · intro s hs' t ht'
    exact le_of_tendsto ((ht.tendsto_at ht').sub (ht.tendsto_at hs')).norm
      (Eventually.of_forall fun n => (hm (φ n)).time_bound hρ (he _) hs' ht')

omit [CompleteSpace H] in
/-- A uniform initial modulus for the velocities is sufficient to pass
their initial value to the derivative of the limiting displacement. -/
theorem initial_derivative
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    {u : ℝ → H} {φ : ℕ → ℕ} (hu : TendstoUniformlyOn (x ∘ φ) u atTop (Icc 0 T))
    {w₀ : H} (hw : ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ n s, s ∈ Icc 0 T → s < δ → ‖w n s - w₀‖ ≤ c) :
    HasDerivWithinAt u w₀ (Icc 0 T) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hh⟩ := hw c hc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with t ht hlt
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  apply le_of_tendsto (((hu.tendsto_at ht).sub (hu.tendsto_at hz)).sub
    (tendsto_const_nhds (x := (t - 0) • w₀))).norm
  refine Eventually.of_forall fun n => ?_
  let F := fun s => x (φ n) s - s • w₀
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt F (w (φ n) s - w₀) (Icc 0 t) s := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hi : HasDerivAt (fun r : ℝ => r • w₀) w₀ s := by
      simpa using (hasDerivAt_id' s).smul_const w₀
    exact (((hm (φ n)).velocity s (hsub hs)).mono hsub).sub hi.hasDerivWithinAt
  have hl := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s hs => hh _ s (Icc_subset_Icc_right ht.2 hs) (hs.2.trans_lt hlt))
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simpa only [F, Function.comp_apply, sub_zero, zero_smul, sub_right_comm] using hl

end NonLocalLib.Kernel.Trajectory
