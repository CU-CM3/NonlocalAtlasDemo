module

public import NonLocalLib.Application.I6FifthSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conforming nodal functions and their physical coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable [Fintype σ] {D : Form T B A}

/-- Specify the value and weak gradient of each individual nodal
shape function. At Dirichlet nodes the basis entry is zero. The
finite dimensional trial space is their span. -/
structure Hats (D : Form T B A) where
  hat : σ → F
  basis : ∀ i j, ∀ᵐ x ∂volume.restrict (piece T i),
    (B.inc (hat j) x, h • D.grad (hat j) x) =
      if j ∈ (T.S i).nodes ∧ ¬ T.boundary j then (T.S i).phi j x else 0

namespace Hats
variable (L : Hats D)

def trial := Submodule.span ℝ (Set.range L.hat)

def nodal (a : σ → ℝ) := ∑ j, a j • L.hat j

theorem conforming (a : σ → ℝ) : L.nodal a ∈ L.trial := by
  apply Submodule.sum_mem
  exact fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

theorem finite : FiniteDimensional ℝ L.trial :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem sum_ae {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : F →L[ℝ] Lp G 2 (baseVol T)) (a : σ → ℝ) :
    ∀ᵐ x ∂baseVol T, P (L.nodal a) x = ∑ j, a j • P (L.hat j) x := by
  rw [nodal,map_sum]
  simp_rw [map_smul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => a j • P (L.hat j)),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (a j) (P (L.hat j)))] with x he hs
  exact he.trans (by rw [Finset.sum_apply]; exact Finset.sum_congr rfl (fun j _ => hs j))

theorem shape_array (i : ι) (a : σ → ℝ) (ha : ∀ j, T.boundary j → a j = 0) :
    ∀ᵐ x ∂volume.restrict (piece T i),
      (B.inc (L.nodal a) x, h • D.grad (L.nodal a) x) = (T.S i).assemble a x := by
  classical
  filter_upwards [on_piece (L.sum_ae B.inc a) i,on_piece (L.sum_ae D.grad a) i,
    ae_all_iff.mpr (L.basis i)] with x hu hv hφ
  have he : (B.inc (L.nodal a) x, h • D.grad (L.nodal a) x) =
      ∑ j, a j • (B.inc (L.hat j) x,h • D.grad (L.hat j) x) := by
    rw [hu,hv,Finset.smul_sum]
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,smul_comm h]
  rw [he,Shape.assemble]
  let g (j : σ) := a j • (B.inc (L.hat j) x,h • D.grad (L.hat j) x)
  have hz (j : σ) (_ : j ∈ Finset.univ) (hj : j ∉ (T.S i).nodes) : g j = 0 := by
    unfold g
    rw [hφ j,ite_eq_right (fun hp => hj hp.1),smul_zero]
  apply (Finset.sum_subset (Finset.subset_univ (T.S i).nodes) hz).symm.trans
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hb : T.boundary j
  · simp [g,ha j hb]
  simp only [g,hφ j,ite_eq_left (show j ∈ (T.S i).nodes ∧ ¬ T.boundary j from ⟨hj,hb⟩)]

#print axioms shape_array

end Hats

end NonLocalLib.Application.I6.Graded.Fifth
