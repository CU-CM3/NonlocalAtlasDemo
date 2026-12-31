module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import NonLocalLib.Application.G6WeakPartitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport convergence of the spectral row maps
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : Bool}
    {U : I → Lp ℝ 2 μ}

abbrev Coordinates (I : Type*) := EuclideanSpace ℝ I

def tuple (f : I → Ω → ℝ) (x : Ω) : Coordinates I :=
  WithLp.toLp 2 (fun i => f i x)

def direction (m : Bool) (v : Coordinates I) := if m then ‖v‖⁻¹ • v else v

def feature (m : Bool) (f : I → Ω → ℝ) := direction m ∘ tuple f

def canonical (U : I → Lp ℝ 2 μ) := fun i => ⇑(U i)

omit [Nonempty I] in
theorem at_nonzero {y : Coordinates I} (hy : y ≠ 0) (m : Bool) :
    ContinuousAt (direction m) y := by
  cases m
  · exact continuousAt_id
  exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hy)).smul continuousAt_id

omit [Nonempty I] in
theorem direction_meas (m : Bool) : Measurable (direction (I:=I) m) := by
  cases m
  · exact measurable_id
  exact measurable_norm.inv.smul measurable_id

omit [Nonempty I] in
theorem direction_bound (x : Coordinates I) : ‖direction true x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h,direction]
  simp [direction,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

omit [Nonempty I] in
theorem direction_back (m : Bool) (x z : Coordinates I) (h : ⟪direction m x,z⟫ = 0) :
    ⟪x,z⟫ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  cases m
  · exact h
  rw [direction,ite_eq_left rfl,real_inner_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx))

omit [Nonempty I] in
theorem feature_meas (m : Bool) (U : I → Lp ℝ 2 μ) : Measurable (feature m (canonical U)) :=
  (direction_meas _).comp ((PiLp.continuous_toLp _ _).measurable.comp
    (Measurable.of_eval fun i => (Lp.stronglyMeasurable (U i)).measurable))

omit [Nonempty I] in
theorem full_span (m : Bool) (hu : Orthonormal ℝ U) :
    Submodule.span ℝ (μ.map (feature m (canonical U))).support = ⊤ := by
  let X := feature m (canonical U)
  let W := Submodule.span ℝ (μ.map X).support
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro z hz
  have hs : ∀ᵐ x ∂μ, X x ∈ (μ.map X).support :=
    ae_of_ae_map (feature_meas _ _).aemeasurable Measure.support_mem_ae
  have hzero : ∑ i, z i • U i = 0 := by
    apply Lp.ext
    refine (Lp.coeFn_finsetSum Finset.univ (fun i => z i • U i)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    filter_upwards [hs,ae_all_iff.mpr fun i => Lp.coeFn_smul (z i) (U i)] with x hx he
    have ht : ⟪tuple (canonical U) x,z⟫ = 0 :=
      direction_back m _ _ ((W.mem_orthogonal z).mp hz _ (Submodule.subset_span hx))
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial,
      tuple,canonical] at ht
    simp only [Finset.sum_apply,he,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact ht
  have h := Fintype.linearIndependent_iff.mp hu.linearIndependent _ hzero
  exact show z = 0 from PiLp.ext h

omit [Nonempty I] in
theorem adequate (m : Bool) (hu : Orthonormal ℝ U) :
    Nonempty (I ↪ (μ.map (feature m (canonical U))).support) := by
  let B := (μ.map (feature m (canonical U))).support
  rcases Function.Embedding.total I B with he|he
  · exact he
  let _ := Finite.of_injective _ (Classical.choice he).injective
  let _ := Fintype.ofFinite B
  apply Function.Embedding.nonempty_of_card_le
  have h := finrank_span_le_card (R:=ℝ) B
  rw [show Submodule.span ℝ B = ⊤ from full_span m hu,finrank_top,finrank_euclideanSpace] at h
  simpa only [Set.toFinset_card] using h

#print axioms at_nonzero
#print axioms direction_meas
#print axioms direction_bound
#print axioms direction_back
#print axioms feature_meas
#print axioms full_span
#print axioms adequate

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : Bool}
    {U : I → Lp ℝ 2 μ}

def axis (i : I) : ℝ →L[ℝ] Coordinates I :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1 : ℝ))

def columns (U : I → Lp ℝ 2 μ) : Lp (Coordinates I) 2 μ :=
  ∑ i, (ContinuousLinearMap.compLpL 2 μ (axis i)) (U i)

omit [Nonempty I] in
theorem columns_ae {f : I → Ω → ℝ} (he : ∀ i, ⇑(U i) =ᵐ[μ] f i) :
    ⇑(columns U) =ᵐ[μ] tuple f := by
  let G : I → Lp (Coordinates I) 2 μ :=
    fun i => ContinuousLinearMap.compLpL 2 μ (axis i) (U i)
  have hb (i : I) : ⇑(G i) =ᵐ[μ] fun x => axis i (U i x) :=
    ContinuousLinearMap.coeFn_compLpL (axis i) (U i)
  change ⇑(∑ i, G i) =ᵐ[μ] tuple f
  filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr hb,Lp.coeFn_finsetSum Finset.univ G]
    with x hx hh hs
  rw [hs]
  apply PiLp.ext
  intro j
  rw [Finset.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  simp [hh,hx,axis,PiLp.single_apply,tuple]

omit [Nonempty I] in
theorem columns_limit {V : ℕ → I → Lp ℝ 2 μ}
    (ht : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 (U i))) :
    Tendsto (fun n => columns (V n)) atTop (𝓝 (columns U)) :=
  tendsto_finsetSum _ fun i _ => ((ContinuousLinearMap.compLpL 2 μ (axis i)).continuous.tendsto _).comp (ht i)

omit [Nonempty I] in
theorem square [IsFiniteMeasure μ] (m : Bool) {f : I → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) :
    MemLp (feature m f) 2 μ := by
  let U i := (hf i).toLp (f i)
  have h : MemLp (tuple f) 2 μ := (Lp.memLp (columns U)).ae_eq
    (columns_ae fun i => (hf i).coeFn_toLp)
  cases m
  · exact h
  exact MemLp.of_bound ((direction_meas true).comp_aemeasurable h.aemeasurable).aestronglyMeasurable
    1 (Eventually.of_forall fun _ => direction_bound _)

omit [Nonempty I] in
theorem raw_limit {f : ℕ → I → Ω → ℝ} {V : ℕ → I → Lp ℝ 2 μ}
    (he : ∀ n i, ⇑(V n i) =ᵐ[μ] f n i)
    (ht : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 (U i))) :
    Tendsto (fun n => (eLpNorm (tuple (f n) - tuple (canonical U)) 2 μ).toReal) atTop (𝓝 0) := by
  apply (tendsto_iff_norm_sub_tendsto_zero.mp (columns_limit ht)).congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [Lp.norm_def]
  have hy : ⇑(columns U) =ᵐ[μ] tuple (canonical U) := columns_ae fun _ => EventuallyEq.rfl
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    ((Lp.coeFn_sub _ _).trans ((columns_ae (he n)).sub hy)))

omit [Nonempty I] in
theorem raw_pointwise {f : ℕ → I → Ω → ℝ} {V : ℕ → I → Lp ℝ 2 μ}
    (he : ∀ n i, ⇑(V n i) =ᵐ[μ] f n i)
    (ht : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 (U i))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => tuple (f (ψ n)) x) atTop (𝓝 (tuple (canonical U) x)) := by
  obtain ⟨ψ,hψ,hs⟩ := (tendstoInMeasure_of_tendsto_Lp (columns_limit ht)).exists_seq_tendsto_ae
  refine ⟨ψ,hψ,?_⟩
  have hy : ⇑(columns U) =ᵐ[μ] tuple (canonical U) := columns_ae fun _ => EventuallyEq.rfl
  filter_upwards [ae_all_iff.mpr (fun n => columns_ae (he n)),hs,hy] with x hx h hw
  rw [← hw]
  exact h.congr' (Eventually.of_forall fun n => hx _)

#print axioms columns_ae
#print axioms columns_limit
#print axioms square
#print axioms raw_limit
#print axioms raw_pointwise

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : Bool}
    {U : I → Lp ℝ 2 μ}

theorem second_norm {g : Ω → H} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  rw [← Lp.norm_toLp _ hg]
  have he : ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq,hx]
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

theorem bounded_limit [IsProbabilityMeasure μ] {U : ℕ → Ω → H} {Y : Ω → H}
    (hu : ∀ n, MemLp (U n) 2 μ) (hy : MemLp Y 2 μ)
    (hu' : ∀ n x, ‖U n x‖ ≤ 1) (hy' : ∀ x, ‖Y x‖ ≤ 1)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 (Y x))) :
    Tendsto (fun n => (eLpNorm (U n - Y) 2 μ).toReal) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ x, ‖(U n - Y) x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (4:ℝ))
      (Eventually.of_forall fun n => ((hu n).sub hy).norm.integrable_sq.aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _),Pi.sub_apply]
      have h2 : ‖U n x - Y x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hu' n x,hy' x])
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (by norm_num)
    filter_upwards [ht] with x hx
    simpa using ((hx.sub (tendsto_const_nhds (x:=Y x))).norm.pow 2)
  rw [integral_zero] at h
  simp_rw [second_norm ((hu _).sub hy)]
  simpa using h.sqrt

#print axioms second_norm
#print axioms bounded_limit

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : Bool}
    {U : I → Lp ℝ 2 μ}

def Regular (m : Bool) (U : I → Lp ℝ 2 μ) :=
  m = true → ∀ᵐ x ∂μ, tuple (canonical U) x ≠ 0

omit [Nonempty I] in
theorem feature_limit [IsProbabilityMeasure μ] {f : ℕ → I → Ω → ℝ} {V : ℕ → I → Lp ℝ 2 μ}
    (he : ∀ n i, ⇑(V n i) =ᵐ[μ] f n i)
    (ht : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 (U i))) (hr : Regular m U) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => feature m (f (ψ n)) x) atTop (𝓝 (feature m (canonical U) x))) ∧
      Tendsto (fun n => (eLpNorm (feature m (f (ψ n)) - feature m (canonical U)) 2 μ).toReal)
        atTop (𝓝 0) := by
  obtain ⟨ψ,hψ,hq⟩ := raw_pointwise he ht
  cases m
  · exact ⟨ψ,hψ,hq,(raw_limit he ht).comp hψ.tendsto_atTop⟩
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun n => feature true (f (ψ n)) x)
      atTop (𝓝 (feature true (canonical U) x)) := by
    filter_upwards [hr rfl,hq] with x hx hl
    exact (at_nonzero hx true).tendsto.comp hl
  have hm (n i) := (Lp.memLp (V n i)).ae_eq (he n i)
  exact ⟨ψ,hψ,hpt,bounded_limit (fun n => square true (hm (ψ n)))
    (square true fun i => Lp.memLp (U i)) (fun _ _ => direction_bound _)
    (fun _ => direction_bound _) hpt⟩

#print axioms feature_limit

end NonLocalLib.Application.G6.Clustering
