module

public import NonLocalLib.Application.P2ShearHistory
public import NonLocalLib.Application.P2ElasticPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · The concentrating shear satisfies the positive-time hypotheses

The example is inserted into the same path structure as the positive
work theorem, including its strong displacement and force states.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Slab

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Kernel.ConcentratingShear NonLocalLib.Kernel.UnitBox
open NonLocalLib.Application.P2.Body

def path (δ : ℝ) : Energy.Path μ where
  δ := δ
  ρ := fun _ => 1
  u := position
  v := velocity
  a := loading
  b := loading
  U := fun t => (square_position t).toLp _
  V := fun t => (square_velocity t).toLp _
  f := fun _ _ _ => 0
  T := fun _ _ => 0
  W := fun _ _ => 0

private theorem uniform {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (t/2) (2*t), ∀ z ∈ Icc (0:ℝ) 1,
      ‖speed s z‖ ≤ C ∧ ‖accel s z‖ ≤ C := by
  let K := Icc (t/2) (2*t) ×ˢ Icc (0:ℝ) 1
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hp (p : ℝ × ℝ) (h : p ∈ K) : 0 < p.2 + p.1^2 :=
    add_pos_of_nonneg_of_pos h.2.1 (sq_pos_of_pos (lt_of_lt_of_le (by linarith : 0 < t/2) h.1.1))
  have hs : ContinuousOn (uncurry speed) K := by
    change ContinuousOn (fun p : ℝ × ℝ => 4*p.2*p.1^3 / (p.2+p.1^2)^3) K
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun p h => pow_ne_zero _ (hp p h).ne')
  have ha : ContinuousOn (uncurry accel) K := by
    change ContinuousOn (fun p : ℝ × ℝ => 12*p.2*p.1^2*(p.2-p.1^2)/(p.2+p.1^2)^4) K
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun p h => pow_ne_zero _ (hp p h).ne')
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hs.prodMk ha)
  refine ⟨max C 0,le_max_right _ _,fun s h z h' => ?_⟩
  have he := hC (s,z) ⟨h,h'⟩
  rw [Prod.norm_def] at he
  exact max_le_iff.mp (he.trans (le_max_left _ _))

theorem regular (δ : ℝ) : (path δ).Regular := by
  refine ⟨memLp_const _,fun s _ => (square_position s).coeFn_toLp,
    fun s _ => (square_velocity s).coeFn_toLp,?_,fun s _ => square_loading s,?_,?_,?_,
    fun s _ => balance δ s,?_,?_⟩
  · exact fun _ _ => integrable_zero _ _ _
  · intro s _
    change MemLp (fun x => (1:ℝ) • loading s x) 2 μ
    simpa only [one_smul] using square_loading s
  · intro s _
    have he : (path δ).pair s = fun _ _ => 0 := by
      funext x y
      simp [Energy.Path.pair,path,localize]
    rw [he]
    exact memLp_const (0 : Vec3)
  · intro s _
    filter_upwards with x
    filter_upwards [Lp.coeFn_zero Vec3 2 μ] with y hy
    simpa [Energy.Path.pair,path,localize] using hy
  · filter_upwards [cube_ae] with x hx
    exact fun s _ => ⟨(trajectories s hx).1,(trajectories s hx).2,zero_elastic _⟩
  · intro t ht
    obtain ⟨C,hC,hf⟩ := uniform ht
    refine ⟨Icc (t/2) (2*t),Icc_mem_nhds (by linarith) (by linarith),
      fun _ hs => lt_of_lt_of_le (half_pos ht) hs.1,convex_Icc _ _,fun _ => C,memLp_const _,?_⟩
    filter_upwards [cube_ae] with x hx
    intro s hs
    have h := hf s hs (x 0) (Ioc_subset_Icc_self (coord hx 0))
    simpa [path,velocity,loading,norm_smul] using And.intro h.1 (And.intro h.2 hC)

end NonLocalLib.Application.P2.Slab
