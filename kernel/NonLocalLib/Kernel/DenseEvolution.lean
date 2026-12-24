module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Dense initial data for contractive evolutions

Convergence uniform on a time window for a dense class and
a mesh-independent contraction pass to arbitrary initial data.
The observation space may describe only a bounded spatial region.
No continuity in the time variable is required of the approximants.
-/

@[expose] public section
open Filter Topology
namespace NonLocalLib.Kernel.DenseEvolution

variable {X Y I : Type*} [PseudoMetricSpace X] [MetricSpace Y]

def Uniform (u : ℕ → I → Y) (v : I → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, dist (u n t) (v t) < ε

theorem Uniform.at_time {u : ℕ → I → Y} {v : I → Y} (h : Uniform u v) (t : I) :
    Tendsto (fun n => u n t) atTop (𝓝 (v t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (h ε hε).mono (fun _ hn => hn t)

theorem Uniform.unique {u : ℕ → I → Y} {v w : I → Y}
    (hv : Uniform u v) (hw : Uniform u w) : v = w :=
  funext fun t => tendsto_nhds_unique (hv.at_time t) (hw.at_time t)

def Stable (U : ℕ → X → I → Y) : Prop :=
  ∀ n x y t, dist (U n x t) (U n y t) ≤ dist x y

variable {D : Set X} {U : ℕ → X → I → Y}

theorem dense_cauchy (hd : Dense D) (hu : Stable U)
    (h : ∀ y ∈ D, ∃ v, Uniform (fun n => U n y) v)
    (x : X) (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t, dist (U m x t) (U n x t) < ε := by
  have hs : 0 < ε/4 := by linarith
  obtain ⟨y,hy,d⟩ := hd.exists_dist_lt x hs
  obtain ⟨v,hv⟩ := h y hy
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hv (ε/4) hs)
  refine ⟨N,fun m hm n hn t => ?_⟩
  have a := (hu m x y t).trans_lt d
  have b := (hu n x y t).trans_lt d
  have c := hN m hm t
  have e := hN n hn t
  have u := dist_triangle (U m x t) (U m y t) (v t)
  have w := dist_triangle (U n x t) (U n y t) (v t)
  have p := dist_triangle (U m x t) (v t) (U n x t)
  rw [dist_comm (v t)] at p
  linarith only [a,b,c,e,u,w,p]

theorem limit_stable {V : X → I → Y} (hu : Stable U)
    (lim : ∀ x, Uniform (fun n => U n x) (V x)) (x y : X) (t : I) :
    dist (V x t) (V y t) ≤ dist x y :=
  le_of_tendsto (((lim x).at_time t).dist ((lim y).at_time t))
    (Eventually.of_forall fun n => hu n x y t)

/-- Completion on the observation space. Both the uniform limit
and the nonexpansive dependence on data are obtained from the grid. -/
theorem extend [CompleteSpace Y] (hd : Dense D) (hu : Stable U)
    (h : ∀ y ∈ D, ∃ v, Uniform (fun n => U n y) v) :
    ∃ V : X → I → Y, (∀ x, Uniform (fun n => U n x) (V x)) ∧
      (∀ x y t, dist (V x t) (V y t) ≤ dist x y) ∧
      ∀ x v, Uniform (fun n => U n x) v → v = V x := by
  have hpt (x : X) (t : I) : ∃ y, Tendsto (fun n => U n x t) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := dense_cauchy hd hu h x ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn t⟩
  choose V hV using hpt
  have lim (x : X) : Uniform (fun n => U n x) (V x) := by
    intro ε hε
    obtain ⟨N,hN⟩ := dense_cauchy hd hu h x _ (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with m hm
    intro t
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply le_of_tendsto (tendsto_const_nhds.dist (hV x t))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hN m hm n hn t).le
  exact ⟨V,lim,limit_stable hu lim, fun x _ hv => hv.unique (lim x)⟩

#print axioms extend
end NonLocalLib.Kernel.DenseEvolution
