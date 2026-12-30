module

public import NonLocalLib.Application.H5ClockSums
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Convergence of the frozen laws and generator tests
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}

variable (D : Driving μ U π W P r m C)

/-- `b` is the finite-jump term, `N` its count (possibly including
zero jumps). The residual uses the true state at each left endpoint. -/
def Driving.Approximates (D : Driving μ U π W P r m C) (z : X × ℝ)
    (a : ℝ≥0) (δ : ℝ) : Prop :=
  ∃ (N : Ω → ℕ) (b : ℕ → Ω → X × ℝ) (s : Set Ω),
    Measurable N ∧ μ.map N = poissonMeasure (a*r) ∧
    (∀ᵐ p ∂μ, N p = 0 → ∀ i ≤ m, b i p = 0) ∧
    MeasurableSet s ∧ μ.real s ≤ δ ∧
    ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m, ‖residual D.u D.k D.w z i p - b i p‖ ≤ δ

omit [CompleteSpace H] [BorelSpace X] [ProperSpace X] [IsProbabilityMeasure μ] in
theorem Driving.Approximates.control {D : Driving μ U π W P r m C}
    (h : D.Approximates z a δ) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ.real s ≤ δ + (a:ℝ)*r ∧
      ∀ᵐ p ∂μ, p ∉ s → ∀ i ≤ m, ‖residual D.u D.k D.w z i p‖ ≤ δ := by
  obtain ⟨N,b,s,hN,hc,hb,hs,hq,hu⟩ := h
  have hv := (measurableSet_singleton (0:ℕ)).compl
  have hm := some_mark (a*r)
  rw [← hc,measureReal_def,Measure.map_apply hN hv,NNReal.coe_mul] at hm
  refine ⟨s ∪ N ⁻¹' {0}ᶜ, hs.union (hN hv),
    (measureReal_union_le _ _).trans (add_le_add hq hm),?_⟩
  filter_upwards [hb,hu] with p h₁ h₂
  intro hp i hi
  have hn : N p = 0 := by
    by_contra hx
    exact hp (Or.inr hx)
  have hh := h₂ (fun h => hp (Or.inl h)) i hi
  rw [h₁ hn i hi,sub_zero] at hh
  exact hh

/-- Left sums for the driving noise and drift. Convergence in probability
is along the true process, uniformly over the partition endpoints. -/
def LeftSums (μ : Measure Ω) (U : Type*) [MeasurableSpace U]
    (π : (X × ℝ) →L[ℝ] H) (W : Frozen X) (a : ℝ≥0) (z : X × ℝ)
    (P : Measure (Path X)) : Prop :=
  ∀ r : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
    ∃ D : Driving μ U π W P r m C, D.Approximates z a δ

#print axioms Driving.Approximates.control

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}

theorem LeftSums.euler (h : LeftSums μ U π W a z P)
    (hπ : ∀ v, ‖v‖ ≤ ‖π v‖) (r : ℝ≥0) (g : Phase X)
    (he : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    |(∫ y, g y ∂P.map (obs r)) - ∫ y, g y ∂W.grid ((r:ℝ)/m) z m| ≤
      ε + 2*a*(r:ℝ)*‖g‖ := by
  obtain ⟨C,hC,hw⟩ := h r
  obtain ⟨R,hR,hr⟩ := observe_score hπ g (half_pos he)
  let f := fun δ : ℝ => (ε/2 + R*δ^2) + R*(δ^2 * Real.exp (5*C)) + (δ+(a:ℝ)*r)*(2*‖g‖)
  have ht : Continuous f := by unfold f; fun_prop
  have hf : f 0 < ε + 2*a*(r:ℝ)*‖g‖ := by unfold f; linarith
  obtain ⟨δ,hδ,hd⟩ := (eventually_mem_nhdsWithin.and
    ((ht.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.eventually (gt_mem_nhds hf))).exists
  filter_upwards [hw δ hδ,eventually_gt_atTop (0:ℕ)] with m hm hmp
  obtain ⟨D,hD⟩ := hm
  obtain ⟨s,hs,hq,ha⟩ := hD.control
  exact (D.bias z g hπ hC hmp hR (half_pos he) hr hs ha).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 2*‖g‖))).trans
      (le_of_lt hd))

theorem LeftSums.action (hc : ∀ y, Governs A y (L y))
    (h : LeftSums μ U π W a z (L z)) (hπ : ∀ v, ‖v‖ ≤ ‖π v‖)
    (r : ℝ≥0) (g : Phase X) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, |A.T r g z - ∫ y, g y ∂W.grid ((r:ℝ)/m) z m| ≤
      ε + 2*a*(r:ℝ)*‖g‖ := by
  have hh := h.euler hπ r g he
  rw [integral_map (obs_meas r).aemeasurable (map_continuous g).measurable.aestronglyMeasurable] at hh
  rw [← start_eval hc z r g]
  exact hh

#print axioms LeftSums.euler
#print axioms LeftSums.action

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}

theorem JointExponent.bound_of_sums (h : JointExponent W J a)
    (hc : ∀ y, Governs A y (L y)) (hπ : ∀ v, ‖v‖ ≤ ‖π v‖)
    (hp : ∀ y, LeftSums μ U π W a y (L y))
    (r : ℝ≥0) (c : ℝ) (g : Phase X) :
    ‖A.T r (translate c g) - translate c (A.T r g)‖ ≤ 8*(a:ℝ)*r*‖g‖ := by
  apply phase_size _ (by positivity)
  intro y
  change |A.T _ _ y - translate c (A.T r g) y| ≤ _
  rw [translate_eval]
  apply le_of_forall_pos_le_add
  intro ε he
  have h₁ := (hp y).action hc hπ r (translate c g) (half_pos he)
  have h₂ := (hp (move c y)).action hc hπ r g (half_pos he)
  obtain ⟨m,hm,h₃,h₄⟩ := ((eventually_gt_atTop (0:ℕ)).and (h₁.and h₂)).exists
  have h₅ := h.fixed_cost r c y m hm (map_continuous g).measurable (norm_nonneg g) (phase_le g)
  change |(∫ v, g v ∂W.grid ((r:ℝ)/m) (move c y) m) -
    ∫ v, (translate c g) v ∂W.grid ((r:ℝ)/m) y m| ≤ _ at h₅
  have ht : ‖translate c g‖ ≤ ‖g‖ :=
    phase_size _ (norm_nonneg g) (fun z => phase_le g (move c z))
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*(a:ℝ)*r)
  rw [abs_le] at h₃ h₄ h₅ ⊢
  constructor <;> linarith only [h₃,h₄,h₅,hh]

#print axioms JointExponent.bound_of_sums

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {c : ℝ} {z : X × ℝ} {φ ψ : Phase X}
    {ι : Type*} {l : Filter ι} {u : ι → ℝ} {g : ι → Phase X}

/-- No uniform derivative in the starting point, image in C₀, or
invariant generator domain is required. -/
def PointTests (A : Action (Phase X)) (F : Coefficients X d) : Prop :=
  ∀ φ : Phase X, Test2 φ → ∀ z, Tendsto (fun h : ℝ =>
    h⁻¹ * (A.T h φ z - φ z)) (𝓝[>] 0) (𝓝 (formula F φ z))

def LinearCost (A : Action (Phase X)) (c C : ℝ) : Prop :=
  ∀ t > 0, ∀ φ, ‖A.T t (translate c φ) - translate c (A.T t φ)‖ ≤ C*t*‖φ‖

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem eval_cont (z : X × ℝ) : Continuous fun φ : Phase X => φ z := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro φ ψ
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
  exact phase_le (φ-ψ) z

omit [BorelSpace X] [ProperSpace X] in
theorem PointTests.fixed (h : PointTests A F) (hφ : Test2 φ) (c : ℝ) (z : X × ℝ) :
    Tendsto (fun t => A.deviation (translate c) φ t z) (𝓝[>] 0) (𝓝 0) := by
  have he := (h _ (hφ.move c) z).sub (h _ hφ (move c z))
  rw [formula_shift,sub_self] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  change t⁻¹ * (_ - _) - t⁻¹ * (_ - _) =
    t⁻¹ * (A.T t (translate c φ) z - translate c (A.T t φ) z)
  rw [translate_eval,translate_eval]
  ring

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem LinearCost.scaled (h : LinearCost A c C) (ht : 0 < t) (φ : Phase X) :
    ‖A.deviation (translate c) φ t‖ ≤ C*‖φ‖ := by
  rw [Action.deviation,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (h t ht φ) (inv_nonneg.mpr ht.le)).trans_eq
  field_simp

#print axioms eval_cont
#print axioms PointTests.fixed
#print axioms LinearCost.scaled

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {c : ℝ} {z : X × ℝ} {φ ψ : Phase X}
    {ι : Type*} {l : Filter ι} {u : ι → ℝ} {g : ι → Phase X}

omit [BorelSpace X] in
theorem PointTests.moving (h : PointTests A F) (hC : 0 ≤ C) (ha : LinearCost A c C)
    (hu : Tendsto u l (𝓝[>] 0)) (hg : Tendsto g l (𝓝 φ)) (z : X × ℝ) :
    Tendsto (fun i => A.deviation (translate c) (g i) (u i) z) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := ε/2/(C+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨v,hdv,hv⟩ := Metric.dense_iff.mp (tests_dense X) φ (d/2) (by positivity)
  rw [Metric.mem_ball,dist_comm] at hdv
  have he' := Metric.tendsto_nhds.mp ((h.fixed hv c z).comp hu) _ (half_pos he)
  filter_upwards [he', hu.eventually self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp hg (d/2) (by positivity)] with i hi ht hgi
  have hgv : ‖g i-v‖ < d := by
    rw [← dist_eq_norm]
    linarith [dist_triangle (g i) φ v]
  unfold d at hgv
  rw [lt_div_iff₀ (by positivity : 0 < C+1)] at hgv
  have hs := ((phase_le _ z).trans (ha.scaled (show 0 < u i from ht) (g i-v)))
  rw [Action.deviation_sub] at hs
  apply (dist_triangle _ (A.deviation (translate c) v (u i) z) _).trans_lt
  rw [Real.dist_eq]
  change |A.deviation _ (g i) _ z - A.deviation _ v _ z| ≤ _ at hs
  dsimp only [Function.comp_apply] at hi
  linarith only [hi,hs,hgv,norm_nonneg (g i-v)]

theorem PointTests.after [l.IsCountablyGenerated] (h : PointTests A F)
    (hc : ∀ y, Governs A y (L y)) (hC : 0 ≤ C) (ha : LinearCost A c C)
    (hu : Tendsto u l (𝓝[>] 0)) (hg : Tendsto g l (𝓝 φ)) (z : X × ℝ) (r : ℝ≥0) :
    Tendsto (fun i => A.T r (A.deviation (translate c) (g i) (u i)) z) l (𝓝 0) := by
  have := (hc z).prob
  let q := fun i => A.deviation (translate c) (g i) (u i)
  have hh : Tendsto (fun i => ∫ p, q i (p r) ∂L z) l (𝓝 (∫ _p, (0:ℝ) ∂L z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C*(‖φ‖+1))
      (f:=fun _ => 0) _ _ (integrable_const _)
    · exact Eventually.of_forall fun p => h.moving hC ha hu hg (p r)
    · exact Eventually.of_forall fun i => (test_int (L z) r (q i)).aestronglyMeasurable
    filter_upwards [hu.eventually self_mem_nhdsWithin,
      hg.norm.eventually_le_const (by linarith : ‖φ‖ < ‖φ‖+1)] with i ht hgi
    exact Eventually.of_forall fun p => ((phase_le _ (p r)).trans
      (ha.scaled (show 0 < u i from ht) _)).trans (mul_le_mul_of_nonneg_left hgi hC)
  simp_rw [start_eval hc,integral_zero] at hh
  exact hh

#print axioms PointTests.moving
#print axioms PointTests.after

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {c : ℝ} {z : X × ℝ} {φ ψ : Phase X}
    {ι : Type*} {l : Filter ι} {u : ι → ℝ} {g : ι → Phase X}

theorem PointTests.sandwich (h : PointTests A F)
    (hc : ∀ y, Governs A y (L y)) (hC : 0 ≤ C) (ha : LinearCost A c C)
    (z : X × ℝ) (ht : 0 ≤ t) (g : Phase X) :
    A.T t g (move c z) = A.T t (translate c g) z := by
  let q := fun s => A.T s (translate c (A.T (t-s) g)) z
  have hv {ι : Type} {l : Filter ι} {f : ι → ℝ} {s : ℝ} (hs : s ≤ t)
      (hf : Tendsto f l (𝓝 s)) (he : ∀ᶠ i in l, f i ≤ t) :
      Tendsto (fun i => A.T (t-f i) g) l (𝓝 (A.T (t-s) g)) := by
    apply (A.cont g (t-s) (sub_nonneg.mpr hs)).tendsto.comp
      (show Tendsto (fun i => t-f i) l (𝓝[Ici 0] (t-s)) from ?_)
    exact tendsto_nhdsWithin_iff.mpr ⟨hf.const_sub t,he.mono fun _ h => sub_nonneg.mpr h⟩
  have hq : ContinuousOn q (Icc 0 t) := by
    intro s hs
    have hi : Tendsto id (𝓝[Icc 0 t] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
    have ht' := hv hs.2 hi (Filter.Eventually.mono self_mem_nhdsWithin fun _ h => h.2)
    have hu : Tendsto id (𝓝[Icc 0 t] s) (𝓝[Ici 0] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hi,Filter.Eventually.mono self_mem_nhdsWithin fun _ h => h.1⟩
    exact (eval_cont z).continuousAt.tendsto.comp
      (A.joint hu hs.1 ((translate c).continuous.continuousAt.tendsto.comp ht'))
  have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt q 0 (Ici s) s := by
    intro s hs
    rw [hasDerivWithinAt_iff_tendsto_slope,show Ici s \ {s} = Ioi s by ext v; simp [lt_iff_le_and_ne]]
    have hi : Tendsto id (𝓝[>] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun u => u-s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Filter.Eventually.mono self_mem_nhdsWithin fun _ hu => sub_pos.mpr hu⟩
      simpa using hi.sub_const s
    have hl : ∀ᶠ u in 𝓝[>] s, u ≤ t := hi.eventually_le_const hs.2
    have hk := h.after hc hC ha hp (hv hs.2.le hi hl) z ⟨s,hs.1⟩
    refine hk.congr' ?_
    filter_upwards [hl,self_mem_nhdsWithin] with u hu hu'
    have hb := sub_nonneg.mpr hu
    have he : 0 ≤ u-s := sub_nonneg.mpr (le_of_lt hu')
    change A.T s (A.deviation (translate c) (A.T (t-u) g) (u-s)) z = _
    rw [Action.deviation,map_smul,map_sub,← A.add hs.1 he,← A.add he hb,
      show s+(u-s) = u by ring,show u-s+(t-u) = t-s by ring,slope_def_module]
    rfl
  have hh := constant_of_has_deriv_right_zero hq hd t ⟨ht,le_refl _⟩
  simpa only [q,sub_self,A.unit,sub_zero,translate_eval] using hh.symm

theorem PointTests.additive (h : PointTests A F)
    (hc : ∀ y, Governs A y (L y)) (hC : 0 ≤ C) (ha : ∀ c, LinearCost A c C) :
    Additive A :=
  additive_by_evaluation (fun z c _ ht g => h.sandwich hc hC (ha c) z ht g)

#print axioms PointTests.sandwich
#print axioms PointTests.additive

end NonLocalLib.Application.H5Path
