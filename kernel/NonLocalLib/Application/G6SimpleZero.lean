module

public import NonLocalLib.Application.G6GroundMode
public import NonLocalLib.Application.G6WholeBlock
public import NonLocalLib.Kernel.GraphLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An eventually simple first eigenvalue and nonvanishing rows
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Neumann
open Filter Topology Set Module NormedSpace
open NonLocalLib.Kernel.VariationalSpectrum
open scoped RealInnerProductSpace ENNReal Classical

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {Y Z : Type*}
    {G : Form H Z} {F : ℕ → Form H Y} {k : ℕ} {a b : ℝ}

open NonLocalLib.Kernel.GraphOperator NonLocalLib.Kernel.RadialGraph

variable {I : Type*} [Fintype I]

def PositiveNull (T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) :=
  ∃ x, T x = 0 ∧ ∀ i, 0 < x i

theorem null_of_weight (w : I → I → ℝ) (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    PositiveNull (op w d) := by
  let x := (WithLp.toLp 2 (fun i => (d i)⁻¹) : EuclideanSpace ℝ I)
  refine ⟨x,?_,fun i => inv_pos.mpr (hd i)⟩
  ext i
  change d i * ∑ j, w i j * (d i * (d i)⁻¹ - d j * (d j)⁻¹) = 0
  simp [mul_inv_cancel₀ (hd _).ne']

theorem nonneg_rank (T : H →ₗ[ℝ] H) (pos : ∀ x, 0 ≤ ⟪T x,x⟫)
    {x : H} (hx : ‖x‖ = 1) (he : T x = a • x) : 0 ≤ a := by
  have h := pos x
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow,mul_one] at h
  exact h

theorem null_rank (T : H →ₗ[ℝ] H) (hs : T.IsSymmetric) (B : OrthonormalBasis I ℝ H)
    (r : I → ℝ) (hb : ∀ i, T (B i) = r i • B i) {v : H} (hv : T v = 0) (hn : v ≠ 0) :
    ∃ i, r i = 0 := by
  by_contra! h
  apply hn
  rw [← B.sum_repr v]
  apply Finset.sum_eq_zero
  intro i _
  have he := hs (B i) v
  rw [hb,hv,real_inner_smul_left,inner_zero_right] at he
  rw [B.repr_apply_apply,(mul_eq_zero.mp he).resolve_left (h i),zero_smul]

theorem simple_null {T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}
    (hT : T.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪T x,x⟫)
    (h0 : PositiveNull T) (B : OrthonormalBasis (Fin (Fintype.card I)) ℝ (EuclideanSpace ℝ I))
    (r : Fin (Fintype.card I) → ℝ) (hb : ∀ i, T (B i) = r i • B i)
    (hm : Monotone r) (j : Fin (Fintype.card I)) (hj : j.val = 0) : r j = 0 := by
  obtain ⟨x,hx,hh⟩ := h0
  have hn : x ≠ 0 := by
    intro he
    have hp := hh (Fintype.equivFin I |>.symm <| j)
    rw [he] at hp
    exact lt_irrefl _ hp
  obtain ⟨i,hi⟩ := null_rank T hT B r hb hx hn
  exact le_antisymm ((hm (show j ≤ i from Fin.le_def.mpr (hj ▸ Nat.zero_le _))).trans hi.le)
    (nonneg_rank T hpos (B.orthonormal.norm_eq_one j) (hb j))

theorem nonzero_entries {T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}
    (hs : T.IsSymmetric) (h0 : PositiveNull T)
    (B : OrthonormalBasis (Fin (Fintype.card I)) ℝ (EuclideanSpace ℝ I))
    (r : Fin (Fintype.card I) → ℝ) (hb : ∀ i, T (B i) = r i • B i)
    (j : Fin (Fintype.card I)) (hj : r j = 0) (hd : ∀ i, r j = r i → i = j)
    {y : EuclideanSpace ℝ I} (hy : ‖y‖ = 1) (he : T y = r j • y) :
    ∀ i, y i ≠ 0 := by
  let p : Unit → Fin (Fintype.card I) := fun _ => j
  let f : Unit → EuclideanSpace ℝ I := fun _ => y
  have ho : Orthonormal ℝ f := ⟨fun _ => hy,fun i l h => (h (Subsingleton.elim i l)).elim⟩
  have ha := all_vectors T hs B r hb p (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ i h => ⟨(),(hd i h).symm⟩) ho (fun _ => he)
  obtain ⟨x,hx,hh⟩ := h0
  have hm : x ∈ Submodule.span ℝ (range f) := by
    rw [ha]
    exact Submodule.subset_span ⟨(),by change T x = r j • x;rw [hx,hj,zero_smul]⟩
  have hz : range f = {y} := by simp [f]
  rw [hz] at hm
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
  intro i h
  have hp := hh i
  rw [PiLp.smul_apply,h,smul_zero] at hp
  exact lt_irrefl _ hp

#print axioms null_of_weight
#print axioms nonneg_rank
#print axioms null_rank
#print axioms simple_null
#print axioms nonzero_entries

end NonLocalLib.Application.G6.Neumann

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

variable {S : Sampling μ (pointsLaw z) (stepSize ε)}
    {C : Cloud S} {T : Matrices} {s : ℕ → ℝ} {F : ℕ → (E → ℝ) → ℝ}
    {c : ℝ} {A : Represents C F T s} {k : ℕ}
variable {h : Region D μ ρ a b} {L : Tower (weakSpace h m)}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem positive_vector (C : Cloud S) (hη : Profile η) (d n : ℕ) :
    PositiveNull (originalOp η d C n) ∧ PositiveNull (normalizedOp η d C n) := by
  refine ⟨null_of_weight _ _ (fun _ => zero_lt_one),null_of_weight _ _ ?_⟩
  intro i
  have hd : 0 < NonLocalLib.Kernel.RadialGraph.weight η d (stepSize ε n) (C.x n) i i := by
    rw [NonLocalLib.Kernel.RadialGraph.weight,dist_self,zero_div]
    exact div_pos hη.origin (pow_pos (S.pos n) _)
  exact inv_pos.mpr (Real.sqrt_pos.mpr (Finset.sum_pos'
    (fun j _ => weight_pos hη d (S.pos n) (C.x n) i j) ⟨i,Finset.mem_univ _,hd⟩))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem graph_first (A : Represents C F T s) (n : ℕ) (h0 : PositiveNull (T n)) :
    A.value 0 n = 0 := by
  let N := Fintype.card (Labels n)
  let B := ((A.symm n).eigenvectorBasis (dimension (Labels n))).reindex Fin.revPerm
  let r (j : Fin N) := A.value j.val n
  have hb (j : Fin N) : T n (B j) = r j • B j := by
    unfold B
    rw [OrthonormalBasis.reindex_apply]
    unfold r
    rw [Represents.value,dite_eq_left j.isLt]
    exact (A.symm n).apply_eigenvectorBasis _ _
  exact simple_null (A.symm n) (A.positive n) h0 B r hb
    (fun _ j hij => sorted_values A hij j.isLt) ⟨0,by simp [Labels]⟩ rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem nonzero_graph (A : Represents C F T s) (n : ℕ) (h0 : PositiveNull (T n))
    (hd : ∀ j, j < Fintype.card (Labels n) → A.value 0 n = A.value j n → j = 0)
    {y : E → ℝ} (hy : Eigenvector C T n (A.value 0 n) y) :
    ∀ i, y (C.x n i) ≠ 0 := by
  let N := Fintype.card (Labels n)
  let B := ((A.symm n).eigenvectorBasis (dimension (Labels n))).reindex Fin.revPerm
  let r (j : Fin N) := A.value j.val n
  have hb (j : Fin N) : T n (B j) = r j • B j := by
    unfold B
    rw [OrthonormalBasis.reindex_apply]
    unfold r
    rw [Represents.value,dite_eq_left j.isLt]
    exact (A.symm n).apply_eigenvectorBasis _ _
  have hn := nonzero_entries (A.symm n) h0 B r hb ⟨0,by simp [Labels]⟩ (graph_first A n h0)
    (fun j he => Fin.ext (hd j j.isLt he)) hy.1 hy.2
  intro i hi
  exact hn i (by simp [coords,hi])

def ZeroLevel (A : Represents C F T s) :=
  (∀ n, A.value 0 n = 0) ∧ ∀ᶠ n in atTop,
    (∀ j, 0 < j → j < Fintype.card (Labels n) → 0 < A.value j n) ∧
    ∀ y : E → ℝ, Eigenvector C T n (A.value 0 n) y → ∀ i, y (C.x n i) ≠ 0

theorem Comparison.zero_level (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (h0 : ∀ n, PositiveNull (T n)) :
    ZeroLevel A := by
  have he (n) := graph_first A n (h0 n)
  refine ⟨he,?_⟩
  have hh := V.separate L (show L.r 0 < L.r 1 by rw [first_zero];exact next_positive L)
  filter_upwards [hh] with n hn
  rw [he] at hn
  have hh' (j) (hj : 0 < j) (hb : j < Fintype.card (Labels n)) :
      0 < A.value j n := hn.trans_le (sorted_values A hj hb)
  refine ⟨hh',fun _ hy => nonzero_graph A n (h0 n) ?_ hy⟩
  intro j hj hq
  rw [he] at hq
  exact Nat.eq_zero_of_not_pos fun hp => (hh' j hp hj).ne hq

#print axioms positive_vector
#print axioms graph_first
#print axioms nonzero_graph
#print axioms Comparison.zero_level

end NonLocalLib.Application.G6.Physical
