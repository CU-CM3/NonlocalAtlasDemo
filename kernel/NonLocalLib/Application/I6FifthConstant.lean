module

public import NonLocalLib.Application.I6FifthLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant box boundaries and a mesh-independent embedding constant
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable {τ : Measure (Plane d)}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {L δ : ℝ} (O : Ordinary T τ G)

def First.constant (d : ℕ) (t : ℝ) : First d where
  u := fun _ => t
  grad := fun _ => 0
  derivative x := by rw [map_zero]; exact hasFDerivAt_const t x
  cgrad := continuous_const

namespace Ordinary

def fixed (t : ℝ) := O.smooth (First.constant d t)

theorem fixed_value (t : ℝ) :
    ∀ᵐ x ∂baseVol T, O.val (O.fixed t) x = t := by
  rw [fixed,O.value_smooth]
  exact read_ae T (First.constant d t).cont

theorem fixed_sign {a b : ℝ} (hs : a ≤ 0 ∧ 0 ≤ b) :
    O.trace (O.fixed a) ≤ 0 ∧ 0 ≤ O.trace (O.fixed b) := by
  constructor
  · apply (Lp.coeFn_le _ _).mp
    filter_upwards [O.trace_smooth (First.constant d a),Lp.coeFn_zero ℝ 2 τ] with x hu hz
    rw [fixed,hu,hz]
    exact hs.1
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [O.trace_smooth (First.constant d b),Lp.coeFn_zero ℝ 2 τ] with x hu hz
  rw [fixed,hu,hz]
  exact hs.2

/-- The proposition defining the embedding constant refers to the two
function spaces, the spectral scale and the trace. There is no mesh,
cutoff, shape parameter, height or control bound in that proposition. -/
def admits (B : Base (Lp ℝ 2 (baseVol T)) F) (s K : ℝ) :=
  1 ≤ K ∧ ∀ w, (s ≤ 1/2 → O.trace w = 0) → B.sob (1-s) (O.val w) (K*‖w‖)

open Classical in
def param (B : Base (Lp ℝ 2 (baseVol T)) F) (s : ℝ) :=
  if h : ∃ K, O.admits B s K then h.choose else 0

variable [IsFiniteMeasure τ] [CompleteSpace G] [CompleteSpace F]

theorem param_eq (D : Form T B A) (hl : collars T τ L) (ha : 1 ≤ A) {s : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) :
    letI := O.lattice
    O.param B s = ((O.data D hl ha).embedding hs).choose := by
  let _ := O.lattice
  have he : ∃ K, O.admits B s K := (O.data D hl ha).embedding hs
  exact dite_eq_left he

theorem admitted (D : Form T B A) (hl : collars T τ L) (ha : 1 ≤ A) {s : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) : O.admits B s (O.param B s) := by
  let _ := O.lattice
  rw [O.param_eq D hl ha hs]
  exact ((O.data D hl ha).embedding hs).choose_spec

#print axioms fixed_sign
#print axioms admitted

end Ordinary

end NonLocalLib.Application.I6.Graded.Fifth
