module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import NonLocalLib.Application.AmbientSigned
public import NonLocalLib.Application.G5FirstDifferences
public import NonLocalLib.Application.G6WeakGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, representing distributional derivatives by measures

Use smooth interior tests and one finite dominating measure for the coordinate derivatives. The sign convention pairs u with the positive divergence.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal ContDiff
open CompactlySupportedContinuousMap NonLocalLib.Application.C10.SignedRiesz
open scoped CompactlySupported
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {U : Set X} {L : (X → ℝ) → ℝ} {C : ℝ}

structure SmoothCost (U : Set X) (L : (X → ℝ) → ℝ) (C : ℝ) : Prop where
  add : ∀ φ ψ, Test U φ → Test U ψ → L (φ + ψ) = L φ + L ψ
  scale : ∀ (c : ℝ) φ, Test U φ → L (c • φ) = c * L φ
  bound : ∀ φ, Test U φ → (∀ x, |φ x| ≤ 1) → |L φ| ≤ C

variable {φ ψ : X → ℝ}

theorem nullTest : Test U (0 : X → ℝ) :=
  ⟨contDiff_const,by simp [HasCompactSupport],by simp⟩

theorem add_tests (h : Test U φ) (g : Test U ψ) : Test U (φ + ψ) :=
  ⟨h.regular.add g.regular,h.compact.add g.compact,
    (tsupport_add φ ψ).trans (union_subset h.inside g.inside)⟩

theorem scale_test (h : Test U φ) (c : ℝ) : Test U (c • φ) :=
  ⟨h.regular.const_smul c,h.compact.smul_left (f:=fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) φ).trans h.inside⟩

theorem SmoothCost.nonnegative (a : SmoothCost U L C) : 0 ≤ C :=
  (abs_nonneg _).trans (a.bound 0 nullTest (by simp))

theorem SmoothCost.scaled (a : SmoothCost U L C) (h : Test U φ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |φ x| ≤ B) : L φ ≤ C * B := by
  rcases hB.eq_or_lt with hB|hB
  · have he : φ = 0 := funext fun x =>
      abs_nonpos_iff.mp ((hf x).trans_eq hB.symm)
    have hh := a.scale 0 φ h
    simpa only [zero_smul,zero_mul,← hB,mul_zero,he] using hh.le
  have hh := a.bound _ (scale_test h B⁻¹) (by
    intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB),
      inv_mul_le_iff₀ hB,mul_one]
    exact hf x)
  rw [a.scale B⁻¹ φ h] at hh
  rw [mul_comm]
  exact (inv_mul_le_iff₀ hB).mp ((le_abs_self _).trans hh)

def diagonal (U : Set X) : Submodule ℝ (Pair X) where
  carrier := {p | Test U p.1 ∧ p.2 = -p.1}
  zero_mem' := ⟨nullTest,by simp⟩
  add_mem' := by
    rintro p q ⟨hp,ep⟩ ⟨hq,eq⟩
    exact ⟨add_tests hp hq,by simp [ep,eq,add_comm]⟩
  smul_mem' := by
    rintro c p ⟨hp,ep⟩
    exact ⟨scale_test hp c,by ext x; simp [ep]⟩

/-- Extend directly on the diagonal of opposite tests. The bound on
the extension controls the *sum* of the two representing masses. -/
theorem SmoothCost.extendPair (a : SmoothCost U L C) :
    ∃ G : Pair X →ₗ[ℝ] ℝ, (∀ f : C_c(X,ℝ), Test U f → G (f,-f) = L f) ∧
      (∀ p : Pair X, G p ≤ C * height p) ∧ (∀ p : Pair X, 0 ≤ p → 0 ≤ G p) := by
  let F : (diagonal U) →ₗ[ℝ] ℝ :=
    { toFun := fun p => L p.val.1
      map_add' := fun p q => a.add _ _ p.property.1 q.property.1
      map_smul' := fun c p => a.scale c _ p.property.1 }
  have h (p : diagonal U) : F p ≤ C * height p.val := by
    apply a.scaled p.property.1 _ (nonneg _)
    intro x
    have hr := right p.val x
    rw [p.property.2,CompactlySupportedContinuousMap.neg_apply] at hr
    exact abs_le.mpr ⟨neg_le.mpr hr,left _ _⟩
  obtain ⟨G,hG,hG'⟩ := exists_extension_of_le_sublinear ⟨diagonal U,F⟩
    (fun p => C * height p) (fun c hc p => by rw [NonLocalLib.Application.C10.SignedRiesz.scale _ _ hc]; ring)
    (fun p q => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (subadditive _ _) a.nonnegative) h
  refine ⟨G,fun f hf => hG ⟨(f,-f),hf,rfl⟩,hG',?_⟩
  intro p hp
  have h₀ : height (-p) ≤ 0 := heightLe _ le_rfl
    (fun x => neg_nonpos.mpr (hp.1 x)) (fun x => neg_nonpos.mpr (hp.2 x))
  have h₁ := (hG' (-p)).trans (mul_nonpos_of_nonneg_of_nonpos a.nonnegative h₀)
  simpa only [map_neg,neg_nonpos] using h₁

variable [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]

theorem SmoothCost.represent (a : SmoothCost U L C) (hu : MeasurableSet U) :
    ∃ m : NonLocalLib.Application.BoundedTest.Charges U C, ∀ φ, Test U φ →
      L φ = (∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg := by
  obtain ⟨G,he,hg,hp⟩ := a.extendPair
  let P : C_c(X,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (G.comp (LinearMap.inl _ _ _)) (fun f hf => hp (f,0) ⟨hf,le_rfl⟩)
  let N : C_c(X,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (G.comp (LinearMap.inr _ _ _)) (fun f hf => hp (0,f) ⟨le_rfl,hf⟩)
  have hPN := NonLocalLib.Application.BoundedTest.joint_mass P N C (by
    intro f hf
    change G (f,0) + G (0,f) ≤ C
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    exact (hg _).trans (mul_le_of_le_one_right a.nonnegative
      (heightLe (f,f) zero_le_one hf hf)))
  let μ := RealRMK.rieszMeasure P
  let ν := RealRMK.rieszMeasure N
  have hm : (μ.restrict U + ν.restrict U) univ ≤ ENNReal.ofReal C := by
    rw [← Measure.restrict_add,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans hPN
  have hz : (μ.restrict U + ν.restrict U) Uᶜ = 0 := by
    rw [← Measure.restrict_add,Measure.restrict_apply hu.compl,compl_inter_self,measure_empty]
  refine ⟨⟨μ.restrict U,ν.restrict U,hm,hz⟩,?_⟩
  intro φ hφ
  have hh (x : X) (hx : x ∉ U) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hφ.inside x) hx)
  change L φ = (∫ x in U, φ x ∂μ) - ∫ x in U, φ x ∂ν
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hh,
    setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  let f : C_c(X,ℝ) := ⟨⟨φ,hφ.regular.continuous⟩,hφ.compact⟩
  change L f = (∫ x, f x ∂RealRMK.rieszMeasure P) - ∫ x, f x ∂RealRMK.rieszMeasure N
  rw [RealRMK.integral_rieszMeasure,RealRMK.integral_rieszMeasure,← he f hφ]
  change G (f,-f) = G (f,0) - G (0,f)
  rw [← map_sub]
  simp

#print axioms nullTest
#print axioms add_tests
#print axioms scale_test
#print axioms SmoothCost.nonnegative
#print axioms SmoothCost.scaled
#print axioms SmoothCost.extendPair
#print axioms SmoothCost.represent

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

def action (u : E → ℝ) (z : E) (φ : E → ℝ) := ∫ x, diff φ z x * u x

def Good (D : Set E) (u : E → ℝ) (z : E) : Prop :=
  ∃ M : ℝ, ∀ φ, Test D φ → (∀ x, |φ x| ≤ 1) → |action u z φ| ≤ M

omit [FiniteDimensional ℝ E] in
theorem smooth_mul (ht : Test D φ) (hf : Integrable f ν) :
    Integrable (fun x => φ x * f x) ν := by
  obtain ⟨C,hC⟩ := ht.compact.exists_bound_of_continuous ht.regular.continuous
  exact hf.bdd_mul ht.regular.continuous.aestronglyMeasurable (Eventually.of_forall hC)

theorem action_int (ht : Test D φ) (hu : SummableField u) (z : E) :
    Integrable (fun x => diff φ z x * u x) vol := by
  have hm := ht.regular.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := (ht.compact.fderiv ℝ).exists_bound_of_continuous hm
  exact hu.finite.bdd_mul (hm.clm_apply continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun x => ((fderiv ℝ φ x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg z)))

theorem action_scale (ht : Test D φ) (c : ℝ) :
    action u z (c • φ) = c * action u z φ := by
  unfold action diff
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_const_smul (ht.regular.differentiable (by simp) x),← mul_assoc]
  rfl

theorem Good.measure (hu : SummableField u) (hd : MeasurableSet D)
    (h : Good D u z) :
    ∃ C, ∃ m : NonLocalLib.Application.BoundedTest.Charges D C, ∀ φ, Test D φ →
      action u z φ = (∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,SmoothCost.represent (L:=action u z) ⟨?_,fun c _ ht => action_scale ht c,hC⟩ hd⟩
  intro f g hf hg
  unfold action
  rw [← integral_add (action_int hf hu z) (action_int hg hu z)]
  apply integral_congr_ae
  filter_upwards with x
  unfold diff
  rw [fderiv_add (hf.regular.differentiable (by simp) x)
    (hg.regular.differentiable (by simp) x),← add_mul]
  rfl

theorem Good.subtract (hu : SummableField u) (hz : Good D u z) (hk : Good D u k) :
    Good D u (z-k) := by
  obtain ⟨B,hB⟩ := hz
  obtain ⟨C,hC⟩ := hk
  refine ⟨B+C,fun φ ht hb => ?_⟩
  have he : action u (z-k) φ = action u z φ - action u k φ := by
    unfold action
    rw [← integral_sub (action_int ht hu z) (action_int ht hu k)]
    simp only [diff,map_sub,sub_mul]
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (hB φ ht hb) (hC φ ht hb))

theorem Good.scale (hz : Good D u z) (c : ℝ) : Good D u (c • z) := by
  obtain ⟨B,hB⟩ := hz
  refine ⟨|c| * B,fun φ ht hb => ?_⟩
  have he : action u (c • z) φ = c * action u z φ := by
    simp only [action,diff,map_smul,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB φ ht hb) (abs_nonneg _)

/-- Two good directions suffice for any prescribed direction after
rescaling. No exceptional set has to avoid the coordinate axes. -/
theorem all_good_directions (hu : SummableField u) (hr : 0 < r)
    (h : ∀ᵐ z ∂volume, ‖z‖ ≤ r → Good D u z)
    (z : E) : Good D u z := by
  let t := r/2 / (‖z‖+1)
  have ht : 0 < t := by unfold t; positivity
  have hs : ‖t • z‖ ≤ r/2 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  have hv := (measurePreserving_add_right volume (t • z)).quasiMeasurePreserving.ae h
  obtain ⟨x,hx,h1,h2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0:E) (half_pos hr)).ne' (ae_restrict_of_ae (h.and hv))
  have hx' : ‖x‖ < r/2 := by simpa using hx
  have hd := h1 (by linarith only [hr,hx'])
  have he := h2 ((norm_add_le _ _).trans (by linarith only [hx',hs]))
  have he' := (Good.subtract hu he hd).scale t⁻¹
  rw [add_sub_cancel_left,inv_smul_smul₀ ht.ne'] at he'
  exact he'

#print axioms smooth_mul
#print axioms action_int
#print axioms action_scale
#print axioms Good.measure
#print axioms Good.subtract
#print axioms Good.scale
#print axioms all_good_directions

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

open NonLocalLib.Application.BoundedTest (Charges)

structure BVData (D : Set E) (u : E → ℝ) (ν : Measure E) (g : E → E) : Prop where
  finite : IsFiniteMeasure ν
  inside : ν Dᶜ = 0
  mem : Integrable g ν
  parts : ∀ z f, Test D f → action u z f = ∫ x, f x * ⟪z,g x⟫ ∂ν

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem coordinate_rn {ξ : Measure E} [IsFiniteMeasure ξ] [IsFiniteMeasure ν]
    (hle : ξ ≤ ν) :
    ∃ d : E → ℝ, Integrable d ν ∧ ∀ φ : E → ℝ,
      (∫ x, φ x ∂ξ) = ∫ x, φ x * d x ∂ν := by
  refine ⟨fun x => (ξ.rnDeriv ν x).toReal,
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ξ univ)).ne,fun φ => ?_⟩
  have he := integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ξ ν)
    (Measure.rnDeriv_lt_top ξ ν) φ
  rw [Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)] at he
  simpa only [smul_eq_mul,mul_comm] using he

omit [FiniteDimensional ℝ E] in
theorem signed_rn {C : ℝ} (m : Charges D C) [IsFiniteMeasure ν]
    (hle : m.pos + m.neg ≤ ν) :
    ∃ d : E → ℝ, Integrable d ν ∧ ∀ φ, Test D φ →
      (∫ x, φ x ∂m.pos) - (∫ x, φ x ∂m.neg) = ∫ x, φ x * d x ∂ν := by
  let := m.pos_finite
  let := m.neg_finite
  obtain ⟨p,hp,ep⟩ := coordinate_rn (ξ:=m.pos) ((Measure.le_add_right le_rfl).trans hle)
  obtain ⟨n,hn,en⟩ := coordinate_rn (ξ:=m.neg) ((Measure.le_add_left le_rfl).trans hle)
  refine ⟨p-n,hp.sub hn,fun φ ht => ?_⟩
  rw [ep,en,← integral_sub (smooth_mul ht hp) (smooth_mul ht hn)]
  simp only [Pi.sub_apply,mul_sub]

theorem assemble_bv {ι : Type*} [Fintype ι] (hu : SummableField u)
    (A : OrthonormalBasis ι ℝ E) (hf : IsFiniteMeasure ν) (hs : ν Dᶜ = 0)
    {d : ι → E → ℝ} (hi : ∀ i, Integrable (d i) ν)
    (h : ∀ i f, Test D f → action u (A i) f = ∫ x, f x * d i x ∂ν) :
    BVData D u ν (fun x => ∑ i, d i x • A i) := by
  refine ⟨hf,hs,integrable_finsetSum _ (f:=fun i x => d i x • A i)
    (fun i _ => (hi i).smul_const _),fun z f ht => ?_⟩
  let c := fun i => ⟪A i,z⟫
  have hz : ∑ i, c i • A i = z := by
    simpa only [c,A.repr_apply_apply] using A.sum_repr z
  have h1 (x : E) : f x * ⟪z,∑ i, d i x • A i⟫ = ∑ i, c i * (f x * d i x) := by
    rw [inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right,real_inner_comm]
    unfold c
    ring
  have h2 (x : E) : diff f z x * u x = ∑ i, c i * (diff f (A i) x * u x) := by
    conv_lhs => rw [← hz,diff,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_assoc]
    rfl
  unfold action
  simp_rw [h1,h2]
  rw [integral_finsetSum _ (f:=fun i x => c i * (f x * d i x))
    (fun i _ => (smooth_mul ht (hi i)).const_mul _),
    integral_finsetSum _ (f:=fun i x => c i * (diff f (A i) x * u x)) (fun i _ =>
      (action_int ht hu (A i)).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_const_mul,← h i f ht]
  rfl

theorem bv_from_tests (hd : MeasurableSet D) (hu : SummableField u)
    (h : ∀ z, Good D u z) : ∃ ν g, BVData D u ν g := by
  let A := stdOrthonormalBasis ℝ E
  choose C m hm using fun i => (h (A i)).measure hu hd
  let ν := ∑ i, ((m i).pos + (m i).neg)
  have hν (i) : (m i).pos + (m i).neg ≤ ν :=
    Finset.single_le_sum (f:=fun j => (m j).pos + (m j).neg)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  have hf : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [sum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ =>
      (m i).budget.trans_lt ENNReal.ofReal_lt_top
  have hs : ν Dᶜ = 0 := by
    unfold ν
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i _ => (m i).inside
  choose d hi he using fun i => signed_rn (m i) (hν i)
  exact ⟨ν,_,assemble_bv hu A hf hs hi fun i f ht => (hm i f ht).trans (he i f ht)⟩

#print axioms coordinate_rn
#print axioms signed_rn
#print axioms assemble_bv
#print axioms bv_from_tests

end NonLocalLib.Application.G5.Variation
