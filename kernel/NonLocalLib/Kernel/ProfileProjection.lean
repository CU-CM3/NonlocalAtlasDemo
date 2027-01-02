module

public import NonLocalLib.Kernel.RayleighFlow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.ProfileMidpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Projection of an orbit onto the stationary subspace
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E →L[ℝ] E} {u v : ℝ → E}

def Projects (D : E →L[ℝ] E) (x q : E) :=
  D q = 0 ∧ ∀ y, D y = 0 → ⟪q,y⟫ = ⟪x,y⟫

theorem Projects.unique {x q p : E} (hq : Projects D x q) (hp : Projects D x p) :
    q = p := by
  have hz : D (q-p) = 0 := by rw [map_sub,hq.1,hp.1,sub_zero]
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜:=ℝ),inner_sub_left,hq.2 _ hz,hp.2 _ hz,sub_self]

theorem invariant (hs : Symmetric D) (hu : Orbit D u) (y : E) (hy : D y = 0)
    (t : ℝ) : ⟪u t,y⟫ = ⟪u 0,y⟫ := by
  have hv : Orbit D (fun _ => y) := fun s => by rw [hy]; exact hasDerivAt_const _ _
  exact reflection hs hu hv 0 t 0

variable [CompleteSpace E]

theorem stationary (hs : Symmetric D) (hu : Orbit D u) {q : E} (ht : Tendsto u atTop (𝓝 q)) :
    D q = 0 := by
  apply ext_inner_right ℝ
  intro y
  have he (s : ℝ) : ⟪q,evolve D y s⟫ = ⟪q,y⟫ := by
    have hh : Orbit D (evolve D y) := derivative D y
    have hi := (ht.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).inner (𝕜:=ℝ)
      (tendsto_const_nhds (x:=y))
    apply tendsto_nhds_unique (ht.inner (tendsto_const_nhds (x:=evolve D y s)))
    apply hi.congr
    intro t
    have h := reflection hs hu hh (t+s) (t+s) t
    rw [sub_self,initial,add_sub_cancel_left] at h
    exact h
  have hd := (hasDerivAt_const (0:ℝ) q).inner ℝ (derivative D y 0)
  have heq : (fun s => ⟪q,evolve D y s⟫) = fun _ => ⟪q,y⟫ := funext he
  rw [heq,initial,inner_zero_left,add_zero] at hd
  rw [hs,inner_zero_left]
  exact hd.unique (hasDerivAt_const (0:ℝ) _)

theorem endpoint (hs : Symmetric D) (hu : Orbit D u)
    (h : ∀ t, 0 ≤ t → ⟪u t,D (u t)⟫ ≤ 0) :
    ∃ q, Tendsto u atTop (𝓝 q) ∧ Projects D (u 0) q := by
  obtain ⟨q,hq⟩ := CompleteSpace.complete (cauchy hs hu h)
  have ht : Tendsto u atTop (𝓝 q) := hq
  refine ⟨q,ht,stationary hs hu ht,?_⟩
  intro y hy
  exact tendsto_nhds_unique (ht.inner (tendsto_const_nhds (x:=y)))
    (tendsto_const_nhds.congr (fun s => (invariant hs hu y hy s).symm))

omit [CompleteSpace E] in
theorem boosted {A : E →L[ℝ] E} {b : ℝ} (hu : Orbit A u) :
    Orbit (A + b • (1 : E →L[ℝ] E)) (fun t => exp (b*t) • u t) := by
  intro t
  have he := ((((hasDerivAt_id' t).const_mul b).exp).smul (hu t))
  simp only [mul_one] at he
  change HasDerivAt _ (A (exp (b*t) • u t) + b • exp (b*t) • u t) t
  rw [map_smul,smul_smul,mul_comm b (exp (b*t))]
  exact he

omit [CompleteSpace E] in
theorem shifted_symm {A : E →L[ℝ] E} (hs : Symmetric A) (b : ℝ) :
    Symmetric (A + b • (1 : E →L[ℝ] E)) := by
  intro x y
  change ⟪A x + b • x,y⟫ = ⟪x,A y + b • y⟫
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hs]

end NonLocalLib.Kernel.ProfileFlow
