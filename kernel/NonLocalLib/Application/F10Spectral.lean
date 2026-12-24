module

public import NonLocalLib.Application.F10Compact
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F10Spectral

open Set Metric Module Module.End ContinuousLinearMap
open scoped RealInnerProductSpace


/-- Enumerate a positive family in decreasing order, retaining multiplicities. -/
theorem sort {ι : Type} [Infinite ι] (μ : ι → ℝ)
    (hpos : ∀ i, 0 < μ i) (hf : ∀ a, 0 < a → {i | a ≤ μ i}.Finite) :
    ∃ p : ℕ ≃ ι, Antitone (fun n => μ (p n)) := by
  classical
  have pick (T : Finset ι) : ∃ i, i ∉ T ∧ ∀ j ∉ T, μ j ≤ μ i := by
    obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset T
    let S := {i | μ j ≤ μ i} \ (T : Set ι)
    have hS : S.Finite := (hf _ (hpos j)).sdiff
    obtain ⟨i,hi,hm⟩ := hS.toFinset.exists_max_image μ
      ⟨j,hS.mem_toFinset.mpr ⟨show μ j ≤ μ j from le_rfl,hj⟩⟩
    rw [hS.mem_toFinset] at hi
    refine ⟨i,hi.2,fun l hl => ?_⟩
    rcases le_total (μ l) (μ j) with h|h
    · exact h.trans hi.1
    exact hm l (hS.mem_toFinset.mpr ⟨h,hl⟩)
  choose pickOne hnew hmax using pick
  let T : ℕ → Finset ι := Nat.rec ∅ (fun _ s => insert (pickOne s) s)
  let p (k : ℕ) := pickOne (T k)
  have step (k : ℕ) : T (k+1) = insert (p k) (T k) := rfl
  have hm : Monotone T := monotone_nat_of_le_succ fun k => by
    rw [step]; exact Finset.subset_insert _ _
  have mem (k l : ℕ) (h : k < l) : p k ∈ T l :=
    hm h (show p k ∈ T (k+1) by rw [step]; simp)
  have inj : Function.Injective p := by
    intro k l he
    rcases lt_trichotomy k l with h|h|h
    · exact False.elim (hnew (T l) (he ▸ mem k l h : p l ∈ T l))
    · exact h
    exact False.elim (hnew (T k) (he.symm ▸ mem l k h : p k ∈ T k))
  have onto : Function.Surjective p := by
    intro i
    by_contra hi
    have outside (k : ℕ) : i ∉ T k := by
      induction k with
      | zero => exact Finset.notMem_empty _
      | succ k ih =>
        rw [step,Finset.mem_insert]
        exact not_or.mpr ⟨fun e => hi ⟨k,e.symm⟩,ih⟩
    have hs := (hf _ (hpos i)).subset (show Set.range p ⊆ {j | μ i ≤ μ j} by
      rintro _ ⟨k,rfl⟩; exact hmax (T k) i (outside k))
    exact (Set.infinite_range_of_injective inj) hs
  refine ⟨Equiv.ofBijective p ⟨inj,onto⟩,fun k l h => ?_⟩
  exact hmax (T k) (p l) (fun h' => hnew (T l) (hm h h'))

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem finite_above {ι : Type} {T : E →L[ℝ] E} (hc : IsCompactOperator T)
    {μ : ι → ℝ} {u : ι → E} (ho : Orthonormal ℝ u)
    (he : ∀ i, T (u i) = μ i • u i) (a : ℝ) (ha : 0 < a) :
    {i | a ≤ μ i}.Finite := by
  classical
  let S := {i | a ≤ μ i}
  have h := (isCompactOperator_iff_isCompact_closure_image_closedBall
    T.toLinearMap zero_lt_one).mp hc
  obtain ⟨P,hP,cov⟩ := Metric.totallyBounded_iff.mp h.totallyBounded (a/2) (_root_.half_pos ha)
  let _ := hP.fintype
  have data (i : S) : ∃ y : P, T (u i.val) ∈ ball y.val (a/2) := by
    obtain ⟨y,hy,e⟩ := mem_iUnion₂.mp (cov (subset_closure ⟨u i.val,by
      rw [mem_closedBall,dist_zero_right,ho.norm_eq_one],rfl⟩))
    exact ⟨⟨y,hy⟩,e⟩
  choose G hG using data
  apply finite_coe_iff.mp
  refine Finite.of_injective G ?_
  intro i j hij
  have e := hG i
  rw [hij] at e
  have ht : dist (T (u i.val)) (T (u j.val)) < a :=
    (dist_triangle_right _ _ (G j).val).trans_lt
      ((add_lt_add (mem_ball.mp e) (mem_ball.mp (hG j))).trans_eq (add_halves a))
  by_contra hh
  have hne : i.val ≠ j.val := fun e => hh (Subtype.ext e)
  rw [dist_eq_norm,he,he] at ht
  have ht' := pow_lt_pow_left₀ ht (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,ho.inner_eq_zero hne,
    norm_smul,norm_smul,ho.norm_eq_one,ho.norm_eq_one,
    Real.norm_of_nonneg (ha.le.trans i.property), Real.norm_of_nonneg (ha.le.trans j.property)] at ht'
  nlinarith [show a ≤ μ i.val from i.property, sq_nonneg (μ j.val)]


variable [CompleteSpace E] [CompleteSpace X]

/-- Extract all positive eigenmodes of the compact Gram map. The
associated mass vectors separate every functional on the image. -/
theorem family (A : E →L[ℝ] X) (ha : IsCompactOperator A) :
    ∃ (ι : Type) (μ : ι → ℝ) (u : ι → E),
      Orthonormal ℝ u ∧ (∀ i, 0 < μ i) ∧
      (∀ i v, ⟪A (u i),A v⟫ = μ i * ⟪u i,v⟫) ∧
      (∀ w : X, (∀ i, ⟪A (u i),w⟫ = 0) → ∀ v, ⟪A v,w⟫ = 0) ∧
      (∀ a, 0 < a → {i | a ≤ μ i}.Finite) := by
  classical
  let T := (adjoint A).comp A
  have hc : IsCompactOperator T := ha.clm_comp _
  have hT (u v : E) : ⟪T u,v⟫ = ⟪A u,A v⟫ := adjoint_inner_left A _ _
  have hsym : T.toLinearMap.IsSymmetric := fun u v =>
    (hT u v).trans (adjoint_inner_right A u (A v)).symm
  let F (a : ℝ) := eigenspace T.toLinearMap a
  let J := {a : ℝ // 0 < a}
  let inst (j : J) : FiniteDimensional ℝ (F j.val) := finite_dimensional_eigenspace hc _ j.property.ne'
  let d (j : J) := Module.finrank ℝ (F j.val)
  let b (j : J) : OrthonormalBasis (Fin (d j)) ℝ (F j.val) :=
    stdOrthonormalBasis ℝ (F j.val)
  let I := Σ j : J, Fin (d j)
  let μ (i : I) := i.1.val
  let u (i : I) := (b i.1 i.2).val
  have he (i : I) : T (u i) = μ i • u i :=
    mem_eigenspace_iff.mp (b i.1 i.2).property
  have mass (i : I) (v : E) : ⟪A (u i),A v⟫ = μ i * ⟪u i,v⟫ := by
    rw [← hT,he,real_inner_smul_left]
  have ho : Orthonormal ℝ u := by
    refine ⟨fun i => (b i.1).orthonormal.norm_eq_one i.2,?_⟩
    rintro ⟨j,k⟩ ⟨j',k'⟩ h
    by_cases e : j = j'
    · subst j'
      exact (b j).orthonormal.inner_eq_zero (show k ≠ k' from fun e => h (e ▸ rfl))
    exact hsym.orthogonalFamily_eigenspaces (show j.val ≠ j'.val from fun eq => e (Subtype.ext eq)) (b j k) (b j' k')
  refine ⟨I,μ,u,ho,fun i => i.1.property,mass,?_,finite_above hc ho he⟩
  intro w hw v
  let z := adjoint A w
  have hz (a : ℝ) (x : E) (hx : x ∈ F a) : ⟪x,z⟫ = 0 := by
    by_cases h : 0 < a
    · let j : J := ⟨a,h⟩
      let y : F j.val := ⟨x,hx⟩
      change ⟪(y.val : E),z⟫ = 0
      rw [← (b j).sum_repr y,Submodule.coe_sum,sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [Submodule.coe_smul_of_tower,real_inner_smul_left]
      change _ * ⟪u ⟨j,i⟩,adjoint A w⟫ = 0
      rw [adjoint_inner_right,hw,mul_zero]
    have he' : T x = a • x := mem_eigenspace_iff.mp hx
    have hle : ‖A x‖^2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq,← hT,he',real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (sq_nonneg _)
    have hax : A x = 0 := norm_eq_zero.mp (by nlinarith)
    rw [show z = adjoint A w from rfl,adjoint_inner_right,hax,inner_zero_left]
  have hm : z ∈ (⨆ a, F a)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.iSup_induction (motive := fun y => ⟪y,z⟫ = 0) F hx (fun a y hy => hz a y hy)
      (inner_zero_left _) ?_
    intro p q hp hq
    rw [inner_add_left,hp,hq,zero_add]
  have hz' : z = 0 := by
    rw [show (⨆ a, F a)ᗮ = ⊥ from
      orthogonalComplement_iSup_eigenspaces_eq_bot hc hsym] at hm
    exact hm
  rw [← adjoint_inner_right]
  change ⟪v,z⟫ = 0
  rw [hz',inner_zero_right]

#print axioms sort
#print axioms family

end NonLocalLib.Application.F10Spectral
