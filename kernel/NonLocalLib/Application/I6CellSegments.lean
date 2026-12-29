module
public import NonLocalLib.Application.I6CellPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · a mesh-independent estimate along chords of a convex cell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample NonLocalLib.Kernel Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

def ray (g : Plane d → Plane d) (z x : Plane d) := ⟪g x,z-x⟫/2

def rayCost (d k : ℕ) := PolynomialSample.cost k * ((k:ℝ)+1) * 2^d

theorem ray_nonneg (d k : ℕ) : 0 ≤ rayCost d k :=
  mul_nonneg (mul_nonneg (cost_nonneg k) (by positivity)) (by positivity)

theorem ray_cont (hg : Continuous g) (z : Plane d) : Continuous (ray g z) :=
  (hg.inner (continuous_const.sub continuous_id)).div_const _

theorem OnLines.ray_bound (hf : OnLines k f g) (K : Reference.Region d)
    {z : Plane d} (hz : z ∈ K.cell) :
    (∫ x in K.cell, ray g z x ^ 2) ≤ rayCost d k * ∫ x in K.cell, f x ^ 2 := by
  let F := fun (i : Fin (k+1)) (x : Plane d) => f (Reference.chord x z (PolynomialSample.node k i)) ^ 2
  have hc (i) : Continuous (F i) := by
    unfold F Reference.chord
    exact (hf.value.comp (show Continuous (fun x : Plane d => z +
      (1-PolynomialSample.node k i/2) • (x-z)) by fun_prop)).pow 2
  have hF (i) : Integrable (F i) (volume.restrict K.cell) :=
    (hc i).continuousOn.integrableOn_compact K.compact
  have hs : Continuous (fun x => ∑ i, F i x) :=
    continuous_finsetSum _ (fun i _ => hc i)
  have h1 : Integrable (fun x => ray g z x ^ 2) (volume.restrict K.cell) :=
    ((ray_cont hf.gradient z).pow 2).continuousOn.integrableOn_compact K.compact
  have h2 : Integrable (fun x => PolynomialSample.cost k * ∑ i, F i x) (volume.restrict K.cell) :=
    (continuous_const.mul hs).continuousOn.integrableOn_compact K.compact
  apply (integral_mono h1 h2 (fun x =>
    PolynomialSample.square (hf.degree x z) (hf.slope x z))).trans
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hF i),rayCost,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (cost_nonneg k)
  have ht (i : Fin (k+1)) :
      (∫ x in K.cell, F i x) ≤ (2:ℝ)^d * ∫ x in K.cell, f x ^ 2 :=
    K.chord_bound hz (hf.value.pow 2) (fun _ => sq_nonneg _) (PolynomialSample.segment k i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i))

#print axioms ray_nonneg
#print axioms ray_cont
#print axioms OnLines.ray_bound

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
