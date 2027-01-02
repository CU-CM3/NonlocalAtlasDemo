module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7CubicData
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Two antipodal labels on the circle and the actual equation at p = 2
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open GraphGame

abbrev Vert (n : ℕ) := Bool ⊕ Fin n

def loc (b : Bool) : UnitAddCircle := if b then ↑((1:ℝ)/2) else 0

variable {n : ℕ} (z : Fin n → UnitAddCircle) (h : ℝ)

def posn : Vert n → UnitAddCircle := Sum.elim loc z

def tagged (n : ℕ) : Set (Vert n) := Set.range Sum.inl

def label (x : tagged n) : ℝ := if x.val = Sum.inl true then 1 else 0

def link (h : ℝ) (x y : UnitAddCircle) : ℝ := Φ (dist x y / h)

theorem link_symm (x y : UnitAddCircle) : link h x y = link h y x := by
  unfold link
  rw [dist_comm]

variable {h}
theorem link_bounds (hh : 0 < h) (x y : UnitAddCircle) : link h x y ∈ Icc (0:ℝ) 8 :=
  ⟨phi_nonneg _,phi_bound (div_nonneg dist_nonneg hh.le)⟩

theorem strong {x y : UnitAddCircle} (hh : 0 < h) (hxy : dist x y ≤ h) :
    1 ≤ link h x y := phi_one ((div_le_one hh).mpr hxy)

abbrev net := PseudoMetricSpace.induced (posn z) inferInstance

def equation (h : ℝ) (u : Vert n → ℝ) : Prop :=
  let _ := net z
  Solves 0 Φ (1/2) h 2 (O:=tagged n) label u

def anchored (h : ℝ) : Prop :=
  let _ := net z
  Calder.Connected Φ h (tagged n)

theorem binary (hh : 0 < h) (hcon : anchored z h) :
    (∃! u, equation z h u) ∧ ∀ u, equation z h u → ∀ x, u x ∈ Icc (0:ℝ) 1 := by
  let _ := net z
  have hcn : Calder.Connected Φ h (tagged n) := hcon
  let _ : Nonempty (tagged n) := hcn.labels
  obtain ⟨hu,hr⟩ := dirichlet 0 profile hh le_rfl hcn label
  refine ⟨hu,fun u he x => ?_⟩
  obtain ⟨l,hl⟩ := min_hit (label (n:=n))
  obtain ⟨r,hR⟩ := max_hit (label (n:=n))
  obtain ⟨ha,hb⟩ := hr u he x
  rw [hl] at ha
  rw [hR] at hb
  refine ⟨le_trans ?_ ha,le_trans hb ?_⟩ <;> unfold label <;> split <;> norm_num

theorem data {u : Vert n → ℝ} (he : equation z h u) :
    u (.inl false) = 0 ∧ u (.inl true) = 1 := by
  let _ := net z
  constructor
  · simpa [label] using he.1 ⟨.inl false,⟨false,rfl⟩⟩
  simpa [label] using he.1 ⟨.inl true,⟨true,rfl⟩⟩

abbrev free (u : Vert n → ℝ) (i : Fin n) := u (.inr i)

theorem balance (hh : 0 < h) {u : Vert n → ℝ} (he : equation z h u) (i : Fin n) :
    ∑ j, link h (z i) (z j) * (free u i - free u j) =
      link h (loc true) (z i) * (1-free u i) - link h (loc false) (z i) * free u i := by
  let _ := net z
  have hh' := he.2 (.inr i) (by simp [tagged])
  simp only [laplacian,sub_self,mul_zero,zero_mul,add_zero] at hh'
  have hx := (div_eq_zero_iff.mp hh').resolve_right (profile.degree_pos hh (Sum.inr i : Vert n)).ne'
  change ∑ j : Vert n, link h (z i) (posn z j) * (u j-free u i) = 0 at hx
  rw [Fintype.sum_sum_type,Fintype.sum_bool,(data z he).1,(data z he).2] at hx
  simp only [posn,Sum.elim_inl,Sum.elim_inr] at hx
  rw [link_symm h (loc true),link_symm h (loc false)]
  have hrev : ∑ j, link h (z i) (z j) * (free u i - free u j) =
      -∑ j, link h (z i) (z j) * (u (.inr j)-free u i) := by
    rw [← Finset.sum_neg_distrib]
    simp only [← mul_neg,neg_sub,free]
  rw [hrev]
  linarith

end NonLocalLib.Application.G7.Endpoint
