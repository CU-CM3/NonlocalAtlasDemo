module

public import NonLocalLib.Kernel.CornerGluing
public import Mathlib.Topology.LocallyFinite
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Continuous P1 interpolation on dyadic corner meshes

Local values agree on the closed cells. Extend the resulting continuous
function on the triangle by zero outside. No vanishing boundary trace
is imposed on the nodal values.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open MeasureTheory

variable {n : ℕ} {c : Cell n} {p : Plane}

def interpolate (a : Node n → ℝ) (p : Plane) :=
  if h : ∃ c : Cell n, p ∈ region c then localValue a h.choose p else 0

theorem on_cell (a : Node n → ℝ) (hp : p ∈ region c) :
    interpolate a p = localValue a c p := by
  have h : ∃ c : Cell n, p ∈ region c := ⟨c,hp⟩
  rw [interpolate,dite_eq_left h]
  exact agreement a h.choose_spec hp

theorem outside (a : Node n → ℝ) (hp : p ∉ tile .tip 1) : interpolate a p = 0 := by
  rw [interpolate,dite_eq_right]
  rintro ⟨c,h⟩
  exact hp (inside_unit h)

theorem interpolate_cell_continuous (a : Node n → ℝ) (c : Cell n) :
    ContinuousOn (interpolate a) (region c) :=
  (local_continuous a c).continuousOn.congr (fun _ hp => on_cell a hp)

theorem interpolate_continuous (a : Node n → ℝ) :
    ContinuousOn (interpolate a) (tile .tip 1) := by
  rw [← union_eq n]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun c => tile_closed (kind c) (radius c)) (interpolate_cell_continuous a)

theorem interpolate_measurable (a : Node n → ℝ) : Measurable (interpolate a) := by
  have h : ContinuousOn (interpolate a) (tile .tip 1)ᶜ :=
    (continuous_const (y:=(0:ℝ))).continuousOn.congr fun _ hp => outside a hp
  simpa only [piecewise_same] using
    (interpolate_continuous a).measurable_piecewise h (tile_closed .tip 1).measurableSet

theorem interpolate_affine (a : Node n → ℝ) {q : Plane} (hp : p ∈ region c)
    (hq : q ∈ region c) {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    interpolate a ((1-t) • p + t • q) = (1-t)*interpolate a p + t*interpolate a q := by
  have hw : (1-t) • p + t • q ∈ region c :=
    tile_convex _ _ hp hq (sub_nonneg.mpr h1) ht (sub_add_cancel _ _)
  rw [on_cell a hw,on_cell a hp,on_cell a hq,local_affine]

theorem interpolate_vertex (a : Node n → ℝ) (v : Node n) :
    interpolate a (location v) = a v := by
  obtain ⟨c,hc⟩ := incident v
  rw [on_cell a (vertex_mem hc),local_vertex a hc]

/-- All vertices, including boundary vertices, are retained. -/
def basis (i : Node n) := interpolate (fun j => if i = j then 1 else 0)

theorem basis_vertex (i j : Node n) : basis i (location j) = if i = j then 1 else 0 :=
  interpolate_vertex _ _

theorem basis_bounds (i : Node n) (p : Plane) : basis i p ∈ Icc (0:ℝ) 1 := by
  by_cases h : p ∈ tile .tip 1
  · rw [← union_eq n,mem_iUnion] at h
    obtain ⟨c,hc⟩ := h
    rw [basis,on_cell _ hc]
    exact local_bounded (fun _ => by split <;> norm_num) hc
  rw [basis,outside _ h]
  norm_num

theorem basis_off {i : Node n} (hi : i ∉ vertices c) (hp : p ∈ region c) :
    basis i p = 0 := by
  rw [basis,on_cell _ hp]
  apply local_zero
  intro v hv
  exact ite_eq_right (show i ≠ v from fun e => hi (e ▸ hv))

theorem location_injective (n : ℕ) : Function.Injective (location (n:=n)) := by
  intro i j h
  have he := congrArg (basis i) h
  simp only [basis_vertex] at he
  by_contra hn
  rw [ite_eq_right hn] at he
  exact one_ne_zero he

#print axioms interpolate_measurable
#print axioms interpolate_affine
#print axioms basis_vertex
#print axioms location_injective

end NonLocalLib.Kernel.Corner
