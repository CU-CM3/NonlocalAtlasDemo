module

public import NonLocalLib.Application.N3EnergyOscillation
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Local limits modulo null sets

Vanishing essential oscillation at every interior point
produces a continuous representative. Its value is the
limit through neighborhoods with null sets excluded, so no
reference function is used to select pointwise values.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {v V : ℝ → ℝ} {x ε : ℝ}

def nearAE (x : ℝ) : Filter ℝ := 𝓝 x ⊓ ae volume

theorem nearAE_ne (x : ℝ) : NeBot (nearAE x) := by
  apply inf_neBot_iff_frequently_left.mpr
  intro p h
  exact frequently_ae_mem_iff.mpr ((volume : Measure ℝ).measure_pos_of_mem_nhds h).ne'

theorem nearAE_bound {U : Set ℝ} {c : ℝ} (h : U ∈ 𝓝 x)
    (b : ∀ᵐ y ∂volume, y ∈ U → dist (v y) c ≤ ε) :
    ∀ᶠ y in nearAE x, dist (v y) c ≤ ε := by
  have u : ∀ᶠ y in nearAE x, y ∈ U :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from h).filter_mono inf_le_left
  exact u.mp (b.filter_mono inf_le_right)

theorem SmallOscillation.limit (h : SmallOscillation v x) :
    ∃ c, Tendsto v (nearAE x) (𝓝 c) := by
  let : NeBot (nearAE x) := nearAE_ne x
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,fun t ht => ?_⟩
  obtain ⟨c,U,ho,hu,b⟩ := h (t/3) (by positivity)
  refine ⟨{y | dist y c ≤ t/3},nearAE_bound (ho.mem_nhds hu) b,?_⟩
  intro y hy z hz
  have i : dist y c ≤ t/3 := hy
  have j : dist z c ≤ t/3 := hz
  linarith only [ht,i,j,dist_triangle_right y z c]

theorem local_match (osc : ∀ y ∈ J, SmallOscillation v y)
    (lim : ∀ y ∈ J, Tendsto v (nearAE y) (𝓝 (V y)))
    (hx : x ∈ J) (he : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, dist (V y) (V x) < ε) ∧
      (∀ᵐ y ∂volume, y ∈ U → dist (v y) (V y) ≤ ε) := by
  obtain ⟨c,U,ho,hu,b⟩ := osc x hx (ε/3) (by positivity)
  have a (y : ℝ) (hy : y ∈ U ∩ J) : dist (V y) c ≤ ε/3 := by
    let : NeBot (nearAE y) := nearAE_ne y
    exact le_of_tendsto ((lim y hy.2).dist tendsto_const_nhds)
      (nearAE_bound (ho.mem_nhds hy.1) b)
  refine ⟨U ∩ J,ho.inter isOpen_Ioo,⟨hu,hx⟩,fun y hy => ?_,?_⟩
  · linarith only [a y hy,a x ⟨hu,hx⟩,he,dist_triangle_right (V y) (V x) c]
  filter_upwards [b] with y hy
  intro h
  linarith only [hy h.1,a y h,he,dist_triangle_right (v y) (V y) c]

theorem local_continuity (osc : ∀ y ∈ J, SmallOscillation v y)
    (lim : ∀ y ∈ J, Tendsto v (nearAE y) (𝓝 (V y))) :
    ContinuousOn V J := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro t ht
  obtain ⟨U,ho,hu,b,_⟩ := local_match osc lim hy ht
  filter_upwards [ho.mem_nhds hu] with z hz
  exact b z hz

#print axioms local_continuity

end NonLocalLib.Application.N3.Mixed
