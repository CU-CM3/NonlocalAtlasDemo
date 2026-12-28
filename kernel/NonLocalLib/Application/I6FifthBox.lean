module

public import NonLocalLib.Application.I6FifthTrim
public import NonLocalLib.Application.I6FifthDominated
public import NonLocalLib.Application.I6FifthBubble
public import NonLocalLib.Application.I6FifthShiftedBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong regularity of weak solutions on a box with bounded reaction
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

theorem zero_of_dominated (p f : Field d)
    (hp : ∀ x ∈ frontier (body T), p.u x = 0) (hpos : ∀ x ∈ interior (body T), 0 < p.u x)
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ x ∈ body T, ‖f.u x‖ ≤ K * |p.u x|) :
    smoothPair T f ∈ zeroSpace T := by
  let g := trim p f hp
  have hv := eventually_read f.cont (fun n => (g n).cont)
    (T := T) (fun x hx => (trim_agrees p f hp (interior_subset hx) (hpos x hx)).mono
      (fun _ h => h.1)) f.cont.norm (fun n _ hx => trim_size p f hp n hx)
  obtain ⟨M,_,hM⟩ := cutoff_coefficient
  have hg := eventually_read f.cgrad (fun n => (g n).cgrad)
    (T := T) (fun x hx => (trim_agrees p f hp (interior_subset hx) (hpos x hx)).mono
      (fun _ h => h.2)) (f.cgrad.norm.add ((continuous_const (y := K*M)).mul p.cgrad.norm))
      (fun n x hx => trim_grad_size p f hp hK hM n hx (hf x hx))
  exact mem_closure_of_tendsto (hv.prodMk_nhds hg)
    (Eventually.of_forall fun n => ⟨g n,trim_support p f hp n,rfl⟩)

namespace Axes
variable (E : Axes d) (hx : E.region T) (D : Form T B A)

include hx in
theorem shifted_full (ha : 1 ≤ A) : Dense (D.shifted : Set (Lp ℝ 2 (baseVol T))) := by
  obtain ⟨p,hp,hpos,hm⟩ := E.bubble hx
  apply E.shifted_dense D hx ha
  intro k f hf
  obtain ⟨K,hK,hb⟩ := hm k
  apply zero_of_dominated p f hp hpos hK
  rw [hf]
  exact hb

variable [CompleteSpace F]

include hx in
-- claim: I6-t5-3@1
/-- The right-hand sides of the H² realization are dense on every
rectangular base for the Laplacian with arbitrary bounded nonnegative
reaction. The estimate (3.3) is not needed for this step. -/
theorem dense (hi : D.isotropic) (ha : 1 ≤ A) :
    Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) :=
  D.transfer hi ha (E.shifted_full hx D ha)

include hx in
-- claim: I6-t5-3@1
/-- Here assumption (3.3) is used only after proving density.
No qualitative membership of a weak solution is required. -/
theorem regular (hi : D.isotropic) (ha : 1 ≤ A) (he : Elliptic D)
    (x : Lp ℝ 2 (baseVol T)) : B.inc.adjoint x ∈ D.strong :=
  D.complete_range he (E.dense hx D hi ha) x

include hx in
theorem modes (hi : D.isotropic) (ha : 1 ≤ A) (he : Elliptic D) :
    ∀ i, B.mode i ∈ D.strong :=
  D.mode_strong he (E.dense hx D hi ha)

#print axioms dense
#print axioms regular
#print axioms modes

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
