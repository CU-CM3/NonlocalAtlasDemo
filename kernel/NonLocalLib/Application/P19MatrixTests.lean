module
public import NonLocalLib.Application.P19PlanarTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading the symmetric matrix test in P19 (5.5)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.MatrixTests
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ E)
variable {φ : E → ℝ} {e : E}

def project (e : E) := (innerSL ℝ e).smulRight e
def tensor (φ : E → ℝ) (e x : E) := φ x • project e
def divergence (Φ : E → E →L[ℝ] E) (x : E) :=
  ∑ i, fderiv ℝ Φ x (B i) (B i)
def contract (σ Φ : E →L[ℝ] E) := ∑ i, ⟪σ (B i),Φ (B i)⟫

theorem pair (u v : E) (x : E) :
    ⟪u,tensor φ e x v⟫ = ⟪u,e⟫ * ⟪v,e⟫ * φ x := by
  change ⟪u,φ x • ⟪e,v⟫ • e⟫ = _
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm e v]
  ring

theorem symmetric (x u v : E) :
    ⟪u,tensor φ e x v⟫ = ⟪v,tensor φ e x u⟫ := by
  rw [pair,pair,mul_comm ⟪u,e⟫]

theorem contraction (σ : E →L[ℝ] E) (x : E) :
    contract B σ (tensor φ e x) = ⟪σ e,e⟫ * φ x := by
  rw [contract]
  simp_rw [pair]
  rw [← Finset.sum_mul]
  have h := congrArg (fun z => ⟪σ z,e⟫) (B.sum_repr' e)
  simp only [map_sum,map_smul, sum_inner,real_inner_smul_left] at h
  congr 1
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans h

theorem tensor_div (hd : ContDiff ℝ 1 φ) (x : E) :
    divergence B (tensor φ e) x = fderiv ℝ φ x e • e := by
  have hf := ((hd.differentiable one_ne_zero x).hasFDerivAt.smul_const (project e)).fderiv
  unfold divergence tensor
  rw [hf]
  have h := congrArg (fderiv ℝ φ x) (B.sum_repr' e)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [← h,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ φ x (B i) • ⟪e,B i⟫ • e = _
  rw [smul_smul,real_inner_comm e (B i),mul_comm]


/-- The coefficient of the singular tensor measure. -/
def symmJump (j n : E) : E →L[ℝ] E :=
  (2:ℝ)⁻¹ • ((innerSL ℝ n).smulRight j + (innerSL ℝ j).smulRight n)

theorem size_jump (j n : E) (hn : ‖n‖ = 1) : ‖j‖ ≤ 2 * ‖symmJump j n‖ := by
  have h : (2:ℝ) • symmJump j n n = j + ⟪j,n⟫ • n := by
    change (2:ℝ) • ((2:ℝ)⁻¹ • (⟪n,n⟫ • j + ⟪j,n⟫ • n)) = _
    rw [smul_inv_smul₀ two_ne_zero,real_inner_self_eq_norm_sq,hn,one_pow,one_smul]
  have hx : ‖j‖ ≤ ‖j + ⟪j,n⟫ • n‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,real_inner_smul_right]
    nlinarith [sq_nonneg ⟪j,n⟫,sq_nonneg ‖⟪j,n⟫ • n‖]
  rw [← h,norm_smul,Real.norm_of_nonneg zero_le_two] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (by
    simpa only [hn,mul_one] using (symmJump j n).le_opNorm n) zero_le_two)


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}
variable {D J : Set E} {u N j : E → E} {σ : E → E →L[ℝ] E}

/-- Local regular hypersurface data before any choice of disjoint pieces. -/
def Sheets (k : ℕ) (J : Set E) (N : E → E) : Prop :=
  ∃ (C : ℕ → Set E) (g : ℕ → E → ℝ) (G : ℕ → E → E),
    (∀ i, MeasurableSet (C i)) ∧
    (∀ i, ∀ x ∈ C i, g i x = 0) ∧
    (∀ i, Measurable (G i)) ∧
    (∀ i, ContinuousOn (G i) (C i)) ∧
    (∀ i, ∀ x ∈ C i, G i x ≠ 0) ∧
    (∀ i, ∀ x ∈ C i, HasStrictFDerivAt (g i) (innerSL ℝ (G i x)) x) ∧
    ∀ᵐ x ∂surface k E, x ∈ J → ∃ i, x ∈ C i ∧
      (N x = ‖G i x‖⁻¹ • G i x ∨ N x = -(‖G i x‖⁻¹ • G i x))

theorem orient (hJ : MeasurableSet J) (hN : Measurable N) (h : Sheets k J N) :
    Oriented k J N := by
  obtain ⟨C,g,G,hb,ha,hm,hc,hn,hd,ho⟩ := h
  exact Oriented.of_unoriented hJ hN (fun i => regular_level (hb i) (ha i) (hc i) (hn i) (hd i))
    (fun i => (hm i).norm.inv.smul (hm i)) ho

/-- Distributional symmetric gradient tested on symmetric matrix fields, (5.5). -/
def TestIdentity (k : ℕ) (D J : Set E) (u j N : E → E) (σ : E → E →L[ℝ] E) : Prop :=
  ∀ Φ : E → E →L[ℝ] E, ContDiff ℝ 1 Φ → HasCompactSupport Φ → tsupport Φ ⊆ D →
    (∀ x v z : E, ⟪v,Φ x z⟫ = ⟪z,Φ x v⟫) →
    -(∫ x in D, ⟪u x,divergence B Φ x⟫) =
      (∫ x in D, contract B (σ x) (Φ x)) +
      ∫ x in J, ⟪j x,Φ x (N x)⟫ ∂surface k E

theorem restrict_tests (h : TestIdentity B k D J u j N σ) (v : E)
    (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ D) :
    -(∫ x in D, ⟪u x,v⟫ * fderiv ℝ φ x v) =
      (∫ x in D, ⟪σ x v,v⟫ * φ x) +
      ∫ x in J, ⟪j x,v⟫ * ⟪N x,v⟫ * φ x ∂surface k E := by
  have h₁ : ContDiff ℝ 1 (tensor φ v) := hd.smul (contDiff_const (c:=project v))
  have h₂ : HasCompactSupport (tensor φ v) := hc.smul_right (f':=fun _ => project v)
  have h₃ : tsupport (tensor φ v) ⊆ D := (tsupport_smul_subset_left φ (fun _ => project v)).trans ht
  have hx := h (tensor φ v) h₁ h₂ h₃ symmetric
  simpa only [tensor_div B hd,real_inner_smul_right,contraction,pair,
    mul_comm (fderiv ℝ φ _ v)] using hx

-- claim: P19-t6-10@1
/-- Obtain (6.131) directly using the symmetric matrix tests in (5.5)
and regular local level sets with either choice of normal. Only the
tensor density on the singular part is assumed integrable. -/
theorem from_paper (hd : finrank ℝ E = k+1) (hk : 0 < k)
    (hD : IsOpen D) (hu : IntegrableOn u D) (hs : IntegrableOn σ D)
    (hJ : MeasurableSet J) (hj : Measurable j) (hN : Measurable N)
    (hi : J ⊆ D) (hm : J =ᵐ[surface k E] jumpSet D u) (hc : Sheets k J N)
    (ht : ∀ x ∈ J, ∃ p m : E, p ≠ m ∧ traceAt u x (N x) p ∧
      traceAt u x (-N x) m ∧ j x = p - m)
    (hf : IntegrableOn (fun x => symmJump (j x) (N x)) J (surface k E))
    (hw : TestIdentity B k D J u j N σ) (A : Set E) (hA : MeasurableSet A) :
    jumpMeasure k D A (displacementJumps D u) = surface k E (A ∩ jumpSet D u) := by
  have ho := orient hJ hN hc
  have hh : IntegrableOn j J (surface k E) := by
    refine (hf.norm.const_mul 2).mono' hj.aestronglyMeasurable ?_
    filter_upwards [ho.unit_ae] with x hx
    exact size_jump (j x) (N x) hx
  exact integral_geometric_measure hd hk
    ⟨⟨hD,hu,σ,hs,J,N,j,hi,ho,hm,hj,ht,hh,fun v _ _ hd hc ht => restrict_tests B hw v hd hc ht⟩⟩ A hA


/-- The inner counting functions in (6.130) are measurable in the
completion of the plane measure, including the exceptional directions. -/
theorem screen_measurable (hd : finrank ℝ E = k+1) (h : Deformation k D u)
    {A : Set E} (hA : MeasurableSet A) (v : Directions E) :
    AEMeasurable (fun z => Measure.count (displacementJumps D u v z ∩ chord A v.val z))
      (volume.restrict (intersects D v.val)) := by
  have ht : MeasurableSet (visible h.carrier h.jump v.val) :=
    h.cover.borel.inter (measurableSet_eq_fun
      (dot_measurable h.measurable v.val) measurable_const).compl
  have ha := (h.cover.covered.restrict
    (show A ∩ visible h.carrier h.jump v.val ⊆ h.carrier from fun _ hx => hx.2.1)
    (hA.inter ht)).measurable hd (mem_sphere_zero_iff_norm.mp v.property)
  apply ha.restrict.congr
  filter_upwards [ae_restrict_of_ae (slice_jump_set h hd v)] with z hz
  rw [hz,encounters,chord,chord,chord,preimage_inter,inter_comm]

theorem direction_measurable (hd : finrank ℝ E = k+1) (hk : 0 < k)
    (h : Deformation k D u) {A : Set E} (hA : MeasurableSet A) :
    AEMeasurable (along D A (displacementJumps D u)) (directionMeasure k E) := by
  let := direction_sfinite hd
  have hm := (h.cover.covered.restrict inter_subset_right (hA.inter h.cover.borel)).crofton
    hd (direction_cosine hd hk)
  exact hm.1.aemeasurable.congr ((h.geometry hd).line_counts hd hk A).symm

/-- Existence and uniqueness as a Borel measure, also for infinite area. -/
theorem as_measure (hd : finrank ℝ E = k+1) (hk : 0 < k) (h : SBD k D u) :
    ∃! μ : Measure E, ∀ A : Set E, MeasurableSet A →
      μ A = jumpMeasure k D A (displacementJumps D u) := by
  refine ⟨(surface k E).restrict (jumpSet D u),?_,?_⟩
  · intro A hA
    rw [integral_geometric_measure hd hk h A hA,Measure.restrict_apply hA]
  intro μ hm
  exact Measure.ext fun A hA => by
    rw [hm A hA,integral_geometric_measure hd hk h A hA,Measure.restrict_apply hA]

#print axioms pair
#print axioms symmetric
#print axioms contraction
#print axioms tensor_div
#print axioms size_jump
#print axioms orient
#print axioms restrict_tests
#print axioms from_paper
#print axioms screen_measurable
#print axioms direction_measurable
#print axioms as_measure

end NonLocalLib.Application.P19.MatrixTests
