module

public import NonLocalLib.Application.G6BlockProjection
public import NonLocalLib.Kernel.SpectralEigen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating the complete eigenspace at a repeated level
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

variable {I : Type*} [Fintype I] {N : ℕ}

def collective (T : H →ₗ[ℝ] H) (w : I → ℝ) :=
  Submodule.span ℝ {x | ∃ i, T x = w i • x}

theorem all_vectors [FiniteDimensional ℝ H] (T : H →ₗ[ℝ] H) (hs : T.IsSymmetric)
    (B : OrthonormalBasis (Fin N) ℝ H) (a : Fin N → ℝ)
    (hb : ∀ j, T (B j) = a j • B j)
    (p : I → Fin N) (hp : Function.Injective p)
    (hd : ∀ i j, a (p i) = a j → j ∈ range p)
    {f : I → H} (hf : Orthonormal ℝ f) (he : ∀ i, T (f i) = a (p i) • f i) :
    Submodule.span ℝ (range f) = collective T (a ∘ p) := by
  let W := Submodule.span ℝ (range (B ∘ p))
  have hw : collective T (a ∘ p) ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,hi⟩
    rw [← B.sum_repr x]
    refine Submodule.sum_mem W fun j _ => ?_
    by_cases h : a (p i) = a j
    · obtain ⟨l,rfl⟩ := hd i j h
      exact W.smul_mem _ (Submodule.subset_span ⟨l,rfl⟩)
    have hc := hs (B j) x
    rw [hb,hi,real_inner_smul_right,real_inner_smul_left,Function.comp_apply] at hc
    have hz : ⟪B j,x⟫ = 0 := by
      by_contra hn
      exact h (mul_right_cancel₀ hn hc.symm)
    rw [B.repr_apply_apply,hz,zero_smul]
    exact W.zero_mem
  have hin : Submodule.span ℝ (range f) ≤ collective T (a ∘ p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i,he i⟩
  have heq := Submodule.eq_of_le_of_finrank_le (hin.trans hw)
    (by rw [finrank_span_eq_card hf.linearIndependent];exact
      (finrank_span_eq_card (B.orthonormal.comp p hp).linearIndependent).le)
  exact le_antisymm hin (heq.symm ▸ hw)

#print axioms all_vectors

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

omit [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem sorted_values (A : Represents C F T s) {i j n : ℕ} (hij : i ≤ j)
    (hj : j < Fintype.card (Labels n)) : A.value i n ≤ A.value j n := by
  rw [Represents.value,Represents.value,dite_eq_left (hij.trans_lt hj),dite_eq_left hj]
  exact (A.symm n).eigenvalues_antitone _ (Fin.rev_le_rev.mpr hij)

omit [IsProbabilityMeasure μ] in
theorem Comparison.separate (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) {i j : ℕ} (hij : L.r i < L.r j) :
    ∀ᶠ n in atTop, A.value i n < A.value j n := by
  have hh := mul_lt_mul_of_pos_left hij V.positive
  filter_upwards [((V.values L i).sub (V.values L j)).eventually
    (gt_mem_nhds (sub_neg.mpr hh))] with n hn
  exact lt_of_mul_lt_mul_left (sub_neg.mp hn) (A.scale n)

theorem Comparison.isolated_rank (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (i : ℕ) :
    ∀ᶠ n in atTop, i < Fintype.card (Labels n) ∧
      ∀ j, j < Fintype.card (Labels n) → A.value i n = A.value j n → L.r i = L.r j := by
  obtain ⟨N,hN⟩ := L.gap (V.spectrum h).1 (L.r i)
  have hlow : ∀ᶠ n in atTop, ∀ j : Fin N, A.value i n = A.value j n → L.r i = L.r j := by
    apply eventually_all.mpr
    intro j
    rcases lt_trichotomy (L.r i) (L.r j) with hl|he|hg
    · exact (V.separate L hl).mono fun _ hn hh => (hn.ne hh).elim
    · exact Eventually.of_forall fun _ _ => he
    exact (V.separate L hg).mono fun _ hn hh => (hn.ne hh.symm).elim
  filter_upwards [hlow,V.separate L hN,eventually_ge_atTop i] with n hn hne hi
  refine ⟨by simpa [Labels] using Nat.lt_succ_of_le hi,fun j hj he => ?_⟩
  rcases lt_or_ge j N with hj'|hj'
  · exact hn ⟨j,hj'⟩ he
  exact ((hne.trans_le (sorted_values A hj' hj)).ne he).elim

def Isolated (A : Represents C F T s) (L : Tower (weakSpace h m)) (k n : ℕ) :=
  ∀ i, L.r i = L.r k → i < Fintype.card (Labels n) ∧
    ∀ j, j < Fintype.card (Labels n) → A.value i n = A.value j n → L.r j = L.r k

theorem Comparison.isolated (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (k : ℕ) : ∀ᶠ n in atTop, Isolated A L k n := by
  let I := {i // L.r i = L.r k}
  let _ : Fintype I := (L.finite_block (V.spectrum h).1 (L.r k)).fintype
  filter_upwards [eventually_all.mpr (fun i : I => V.isolated_rank L i)] with n hn i hi
  obtain ⟨hb,hg⟩ := hn ⟨i,hi⟩
  exact ⟨hb,fun j hj he => (hg j hj he).symm.trans hi⟩

#print axioms sorted_values
#print axioms Comparison.separate
#print axioms Comparison.isolated_rank
#print axioms Comparison.isolated

end NonLocalLib.Application.G6.Physical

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

variable {I : Type*} [Fintype I] {p : I → ℕ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [BorelSpace E] in
theorem whole_frame {n : ℕ} {f : I → E → ℝ}
    (hf : FrameAt A p n f) (hp : Function.Injective p)
    (hb : ∀ i, p i < Fintype.card (Labels n))
    (hi : ∀ i j, j < Fintype.card (Labels n) → A.value (p i) n = A.value j n → j ∈ range p) :
    Submodule.span ℝ (range fun i => coords (C.x n) (f i)) =
      collective (T n) (fun i => A.value (p i) n) := by
  let N := Fintype.card (Labels n)
  let B := ((A.symm n).eigenvectorBasis (dimension (Labels n))).reindex Fin.revPerm
  let r (j : Fin N) := A.value j.val n
  let q : I → Fin N := fun i => ⟨p i,hb i⟩
  have hg (j : Fin N) : T n (B j) = r j • B j := by
    unfold B
    rw [OrthonormalBasis.reindex_apply]
    unfold r
    rw [Represents.value,dite_eq_left j.isLt]
    exact (A.symm n).apply_eigenvectorBasis _ _
  have hq : Function.Injective q := fun _ _ he => hp (congrArg Fin.val he)
  have hd (i : I) (j : Fin N) (he : r (q i) = r j) : j ∈ range q := by
    obtain ⟨l,hl⟩ := hi i j j.isLt he
    exact ⟨l,Fin.ext hl⟩
  exact all_vectors (T n) (A.symm n) B r hg q hq hd hf.2 (fun i => (hf.1 i).2)

def WholeBlock (A : Represents C F T s) (L : Tower (weakSpace h m)) (k : ℕ) :=
  ∀ d : ℕ, ∀ p : Fin d → ℕ, Function.Injective p → range p = {i | L.r i = L.r k} →
    ∀ᶠ n in atTop, ∀ f : Fin d → E → ℝ, FrameAt A p n f →
      ∀ g : E → ℝ, coords (C.x n) (blockProject C n f g) =
        (collective (T n) (fun i => A.value (p i) n)).starProjection (coords (C.x n) g)

theorem Comparison.whole (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (k : ℕ) : WholeBlock A L k := by
  intro d p hp hr
  have hq (i) : L.r (p i) = L.r k := by
    have hx := mem_range_self (f:=p) i
    rw [hr] at hx
    exact hx
  filter_upwards [V.isolated L k] with n hn f hf g
  have he := whole_frame hf hp (fun i => (hn _ (hq i)).1)
    (fun i j hj he => hr.symm ▸ (hn _ (hq i)).2 j hj he)
  rw [block_is_projection hf]
  rw [he]

#print axioms whole_frame
#print axioms Comparison.whole

end NonLocalLib.Application.G6.Physical
