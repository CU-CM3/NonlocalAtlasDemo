module

public import NonLocalLib.Application.S12InterpolationSamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Directional projection recovers the coefficient norm

The second moment is exactly the identity for the
continuum and the symmetric discrete rules. Only this
second moment will enter the stability estimate.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {S : Finset (ι → ℤ)} {δ₀ : ℝ}

def siteSquare (h : ι → ℝ) (S : Finset (ι → ℤ)) (U : Displacement ι) :=
  ∑ k : S, ∑ i, (U i (lattice h k))^2

def siteProduct (h : ι → ℝ) (S : Finset (ι → ℤ)) (U V : Displacement ι) :=
  ∑ k : S, ∑ i, U i (lattice h k) * V i (lattice h k)

omit [DecidableEq ι] in
theorem siteSquare_finset (h : ι → ℝ) (S : Finset (ι → ℤ)) (U : Displacement ι) :
    siteSquare h S U = ∑ k ∈ S, ∑ i, (U i (lattice h k))^2 :=
  S.sum_attach (fun k => ∑ i, (U i (lattice h k))^2)

omit [DecidableEq ι] in
theorem siteSquare_nonneg (h : ι → ℝ) (S : Finset (ι → ℤ)) (U : Displacement ι) :
    0 ≤ siteSquare h S U :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem direction_moment (q : SymmetricBonds ν δ) (U : Displacement ι) (x : ι → ℝ) :
    Integrable (fun s => (direction U s x)^2) ν ∧
    (∫ s, (direction U s x)^2 ∂ν) = ∑ i, (U i x)^2 := by
  let g (i j : ι) (s : ι → ℝ) := (s i*s j)*(U i x*U j x)
  have b (i j : ι) (_ : j ∈ Finset.univ) : Integrable (g i j) ν :=
    (q.toMoment.coordinate_int i j).mul_const _
  have b' (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun s => ∑ j, g i j s) ν := integrable_finsetSum _ (b i)
  have e : (fun s => (direction U s x)^2) = fun s => ∑ i, ∑ j, g i j s := by
    funext s
    unfold direction
    rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    ring
  rw [e]
  refine ⟨integrable_finsetSum _ b',?_⟩
  rw [integral_finsetSum _ b']
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (b i)]
  simp only [g,integral_mul_const,q.covariance,unitEntry]
  simp [ite_mul,sq]

theorem samples_moment (q : SymmetricBonds ν δ)
    (h : ι → ℝ) (S : Finset (ι → ℤ)) (U : Displacement ι) :
    Integrable (fun s => ∑ k : S, (samples h S U s k)^2) ν ∧
    (∫ s, ∑ k : S, (samples h S U s k)^2 ∂ν) = siteSquare h S U := by
  have i (k : S) (_ : k ∈ Finset.univ) := (direction_moment q U (lattice h k)).1
  refine ⟨integrable_finsetSum _ i,?_⟩
  unfold samples
  rw [integral_finsetSum _ i]
  exact Finset.sum_congr rfl fun k _ => (direction_moment q U _).2

#print axioms samples_moment

end NonLocalLib.Application.S12.Interpolation
