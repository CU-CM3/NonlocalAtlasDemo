module

public import NonLocalLib.Application.I6SmoothRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Density for every positive shift

Use the dense sine span and the exact eigenvalues of its generators. The weak form of the unshifted Laplacian holds for every trial.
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

namespace Axes
variable (E : Axes d) (D : Form T B A)

theorem source_dense (hx : E.region T) {m : ℝ} (hm : 0 < m) :
    Dense (E.source D m : Set (Lp ℝ 2 (baseVol T))) := by
  have hg (k : Fin d → ℤ) : readField T (E.atom_cont k) ∈ E.source D m := by
    obtain ⟨f,hf,ht,he⟩ := E.atom_test k
    have hz : smoothPair T f ∈ zeroSpace T := by
      obtain ⟨p,hp,hpos,hc⟩ := E.bubble hx
      obtain ⟨K,hK,hb⟩ := hc k
      apply zero_of_dominated p f hp hpos hK
      rw [hf]
      exact hb
    have hem : readField T (lap_cont f) = -E.eigen k • readField T f.cont := by
      apply Lp.ext
      filter_upwards [read_ae T (lap_cont f),read_ae T f.cont,
        Lp.coeFn_smul (-E.eigen k) (readField T f.cont)] with x hv hg hh
      rw [hv,hh,Pi.smul_apply,hg,smul_eq_mul,he]
    have hv : (m+E.eigen k) • readField T f.cont ∈ E.source D m := by
      refine ⟨f,ht,hz,?_⟩
      rw [imageD,hem,neg_smul,sub_neg_eq_add,add_smul]
    have ha := (E.source D m).smul_mem (m+E.eigen k)⁻¹ hv
    have hp := add_pos_of_pos_of_nonneg hm (E.eigen_nn k)
    rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at ha
    have hh : readField T (E.atom_cont k) = readField T f.cont := by
      apply Lp.ext
      filter_upwards [read_ae T (E.atom_cont k),read_ae T f.cont] with x hc hd
      rw [hc,hd,hf]
    rwa [hh]
  exact D.test_density (E.source D m) (fun f hf => E.reads hx hg f.cont hf)

theorem image_weak {m : ℝ} {v : F} {f : Field d}
    (hb : B.inc v = readField T f.cont) (hg : D.grad v = readField T f.cgrad) :
    D.poisson (imageD m T f-m • B.inc v) v := by
  intro w
  rw [hg,real_inner_comm (D.grad w),D.green,hb,imageD,
    sub_right_comm,sub_self,zero_sub,inner_neg_left,real_inner_comm]

#print axioms source_dense
#print axioms image_weak

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
