module
public import NonLocalLib.Kernel.TraceSpanning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reconstruction of a one-sided vector mean from finitely many scalar means
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {w : E → E} {ι : Type*}

theorem capTrace.finite (s : Finset ι) (v : ι → E → E) (a : ι → E)
    (hi : ∀ i, Integrable (v i) volume) (ha : ∀ i, capTrace (v i) x n (a i)) :
    capTrace (fun z => ∑ i ∈ s, v i z) x n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using capTrace.zero (F:=E) x n
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    exact (ha i).add ih (hi i) (integrable_finsetSum _ fun j _ => hi j)

theorem trace_components [Fintype ι] (B : OrthonormalBasis ι ℝ E) (hi : Integrable w volume)
    (h : ∀ p, projectable w x n p) : ∃ a, capTrace w x n a := by
  choose a ha using fun i => h (B i)
  let v := fun i z => ⟪w z,B i⟫ • B i
  have hv (i) : Integrable (v i) volume :=
    (Integrable.inner_const (𝕜:=ℝ) hi (B i)).smul_const (B i)
  have hg (i) : capTrace (v i) x n (a i • B i) := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (B i)
    exact (ha i).map (Integrable.inner_const (𝕜:=ℝ) hi (B i)) L.lipschitzWith
  have he : (fun z => ∑ i, v i z) = w := by
    funext z
    simpa only [v,B.repr_apply_apply,real_inner_comm (w z)] using B.sum_repr (w z)
  have ht := capTrace.finite Finset.univ v _ hv hg
  rw [he] at ht
  exact ⟨_,ht⟩

#print axioms capTrace.finite
#print axioms trace_components

end NonLocalLib.Kernel.Slicing
