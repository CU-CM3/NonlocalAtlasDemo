module

public import NonLocalLib.Application.I6OddApproximation
public import NonLocalLib.Application.I6FifthGraphCells
public import NonLocalLib.Application.I6FifthGraphOptimal
public import NonLocalLib.Application.I6FifthSimplexState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Strong-domain regularity on a simplex with sloping faces

The alternating eigenfunctions provide a dense shifted Laplacian range. The scalar comparison allows arbitrary Lipschitz contrast and bounded measurable reaction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

variable [NeZero d] [CompleteSpace F] {τ : Measure (Plane d)} [IsFiniteMeasure τ] {L : ℝ}

omit [NeZero d] [IsFiniteMeasure τ] in
theorem Ordinary.zero_smooth {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (O : Ordinary T τ G) (D : Form T B A) (hl : collars T τ L) (ha : 1 ≤ A)
    {f : Field d} (hf : ∀ x ∈ frontier (body T), f.u x = 0) :
    smoothPair T f ∈ zeroSpace T := by
  let w := O.smooth (First.lift f)
  have hz : O.trace w = 0 := by
    apply Lp.ext
    filter_upwards [O.trace_smooth (First.lift f),O.boundary,Lp.coeFn_zero ℝ 2 τ]
      with x hx hb hh
    exact hx.trans ((hf x hb).trans hh.symm)
  obtain ⟨v,hv⟩ := O.kernel_exists D hl ha hz
  have he : O.form D v = w := O.injective ((O.image D v).trans hv)
  rw [← D.domain]
  refine ⟨v,Prod.ext ?_ ?_⟩
  · exact hv.trans (O.value_smooth _)
  exact ((O.grad_form D v).symm.trans (congrArg O.grad he)).trans (O.grad_smooth _)

namespace Axes.Chamber
open SineSpan
variable {E : Axes d} (S : E.Chamber T)

variable (D : Form T B A) (G : Strips T τ L)
include S G

omit [NeZero d] in
theorem shifted (ha : 1 ≤ A) : Dense (D.shifted : Set (Lp ℝ 2 (baseVol T))) := by
  have hv (k : Fin d → ℤ) : readField T (cont E k) ∈ D.shifted := by
    obtain ⟨f,hf,he⟩ := S.eigenfunction k
    have hz : smoothPair T f ∈ zeroSpace T :=
      G.ordinary.zero_smooth D G.family ha (fun x hx => by rw [hf]; exact S.zero_faces k hx)
    have hh : readField T (cont E k) = readField T f.cont := by
      apply Lp.ext
      filter_upwards [read_ae T (cont E k),read_ae T f.cont] with x hc hd
      rw [hc,hd,hf]
    rw [hh]
    exact D.shifted_eigen ha f hz (E.eigen_nn k) he
  exact D.test_density D.shifted fun f hf => S.complete hv f.cont hf

theorem loaded (ha : 1 ≤ A) (hs : D.scalarDiffusion) :
    Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) :=
  D.scalar_dense hs ha (S.shifted D G ha)

-- claim: I6-t5-3@1
/-- On an ordered simplex the Dirichlet sine alternants provide the
missing density for the shifted Laplacian. The scalar Lipschitz
coefficient is allowed arbitrary contrast. -/
theorem strong (ha : 1 ≤ A) (hs : D.scalarDiffusion) (hell : Elliptic D)
    (x : Lp ℝ 2 (baseVol T)) : B.inc.adjoint x ∈ D.strong :=
  D.complete_range hell (S.loaded D G ha hs) x

#print axioms strong

end Axes.Chamber

end NonLocalLib.Application.I6.Graded.Fifth
