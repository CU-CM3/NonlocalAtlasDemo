module

public import NonLocalLib.Application.S12InterpolationCutoff
public import NonLocalLib.Application.S12InterpolationReach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Restoring the original exterior samples

A cutoff reference is used only in the estimates. The
actual discrete system has the original exterior coefficients,
including those outside the collar where no smoothness or
growth conditions are imposed. Both its equations and its
error on Ω are invariant under this restoration.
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

open Metric

variable {α β r L μ lam : ℝ}

theorem partial_eq_on {A : Set (ι → ℝ)} (o : IsOpen A) (e : EqOn u v A) (i : ι) :
    EqOn (PD i u) (PD i v) A := by
  intro x hx
  have c := (update_deriv i x (x i)).continuousAt
  have h : line i u x =ᶠ[𝓝 (x i)] line i v x := by
    have b : update x i (x i) ∈ A := by simpa using hx
    filter_upwards [c.eventually (o.mem_nhds b)] with t ht
    exact e ht
  exact h.deriv_eq

theorem local_equation_on (hr : 0 < r)
    (e : ∀ i, EqOn (W i) (U i) (thickening r Ω))
    (pde : LocalProblem Ω μ lam U F) : LocalProblem Ω μ lam W F := by
  intro i x hx
  have a := self_subset_thickening hr Ω hx
  have t (j k l : ι) : PD l (PD k (W j)) x = PD l (PD k (U j)) x :=
    partial_eq_on isOpen_thickening (partial_eq_on isOpen_thickening (e j) k) l a
  rw [← pde i x hx]
  simp only [navier,lap,gradDiv,t]

theorem restore_exterior (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (ho : MeasurableSet Ω)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (ha : 0 < α) (hb : 0 ≤ β)
    (lt : 2*δ+4*H₀ < r)
    (e : ∀ i, EqOn (W i) (U i) (thickening r Ω))
    (s : Solved ν h Ω α β W F V) (err : ErrorBound h Ω W V L) :
    ∃ Y, Solved ν h Ω α β U F Y ∧ ErrorBound h Ω U Y L := by
  let Y := V + (U-W)
  have same (x) (hx : x ∈ Ω) (j : ι) (k) (hk : dist (lattice h k) x ≤ 2*δ+4*H₀) :
      V j (lattice h k) = Y j (lattice h k) := by
    have a := e j (mem_thickening_iff.mpr ⟨x,hx,hk.trans_lt lt⟩)
    simp only [Y,Pi.add_apply,Pi.sub_apply,a,sub_self,add_zero]
  have acts : Collocation ν h Ω α β Y F := by
    intro i k hx
    rw [← operator_near m le hp q hd (same _ hx) α β]
    exact s.equations i k hx
  have ext : ExteriorMatch h Ω U Y := by
    intro i k hx
    simp only [Y,Pi.add_apply,Pi.sub_apply,← s.exterior i k hx]
    ring
  have p : errorDensity h W V =ᵐ[volume.restrict Ω] errorDensity h U Y := by
    filter_upwards [ae_restrict_mem ho] with x hx
    apply Finset.sum_congr rfl
    intro i _
    have a : RK h (V i) x = RK h (Y i) x :=
      reconstruct_near m le hp (fun k hk => same x hx i k (by linarith only [hd,hp,hk]))
    have b := e i (self_subset_thickening (by linarith only [hd,hp,lt] : 0 < r) Ω hx)
    rw [a,b]
  refine ⟨Y,prescribed_unique m le hp hr bounded q hd ha hb
    (arbitrary_rows m le hp q hd U) ext acts,err.1.congr p,?_⟩
  unfold solutionError
  rw [← integral_congr_ae p]
  exact err.2

#print axioms restore_exterior

end NonLocalLib.Application.S12.Interpolation
