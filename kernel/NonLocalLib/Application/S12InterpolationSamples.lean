module

public import NonLocalLib.Application.S12InterpolationChainBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Sampling the bounded physical domain

Every coefficient supported on the grid inside Ω enters
the RK expansion through a finite set of lattice sites.
Projecting all components on s commutes with the finite
expansion, which identifies the correlation with sampled
values of the interpolant.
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

def SiteSet (h : ι → ℝ) (Ω : Set (ι → ℝ)) (S : Finset (ι → ℤ)) : Prop :=
  ∀ k, k ∈ S ↔ lattice h k ∈ Ω

theorem sites_exist (m : Mesh h Hmax) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) :
    ∃ S, SiteSet h Ω S := by
  refine ⟨(gridBox h R).filter (fun k => lattice h k ∈ Ω),?_⟩
  intro k
  rw [Finset.mem_filter]
  exact ⟨And.right,fun e => ⟨in_gridBox m (bounded _ e),e⟩⟩

omit [DecidableEq ι] in
theorem finite_RK (a : SiteSet h Ω S) (z : InteriorArray h Ω U)
    (i : ι) (x : ι → ℝ) :
    RK h (U i) x = ∑ k ∈ S, shape h k x * U i (lattice h k) := by
  apply tsum_eq_sum
  intro k hk
  exact mul_eq_zero_of_right _ (z i k (mt (a k).mpr hk))

def direction (U : Displacement ι) (s x : ι → ℝ) := ∑ i, s i*U i x

def samples (h : ι → ℝ) (S : Finset (ι → ℤ)) (U : Displacement ι)
    (s : ι → ℝ) (k : S) := direction U s (lattice h k)

omit [DecidableEq ι] in
theorem finite_projection (a : SiteSet h Ω S) (z : InteriorArray h Ω U)
    (s x : ι → ℝ) :
    direction (project h U) s x = ∑ k : S, shape h k x * samples h S U s k := by
  unfold direction project samples
  simp only [finite_RK a z,Finset.mul_sum,direction]
  rw [Finset.sum_comm]
  rw [← Finset.sum_attach S]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
theorem sample_correlation (a : SiteSet h Ω S) (z : InteriorArray h Ω U)
    (s t : ι → ℝ) :
    correlation h (fun k : S => k.val) (samples h S U s) t =
    ∑ p : S, samples h S U s p * direction (project h U) s (lattice h p+t) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [finite_projection a z,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms sample_correlation

end NonLocalLib.Application.S12.Interpolation
