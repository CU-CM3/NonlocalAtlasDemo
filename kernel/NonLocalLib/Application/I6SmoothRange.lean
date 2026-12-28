module

public import NonLocalLib.Application.I6SmoothAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Dense shifted trial range

The range consists only of smooth Dirichlet functions with the two face conditions. Sine products are in this class and their shifted images are dense.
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
local notation "dx" => NonLocalLib.Kernel.BoxFlux.deriv

namespace Axes


def imageD (m : ℝ) (T : Board d h C N ι σ) (f : Field d) :=
  m • readField T f.cont - readField T (lap_cont f)

theorem image_plus (m : ℝ) (T : Board d h C N ι σ) (f g : Field d) :
    imageD m T (plus f g) = imageD m T f + imageD m T g := by
  have he : lap (plus f g) = lap f + lap g := by
    funext x
    rw [lap,Pi.add_apply,lap,lap,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact inner_add_right _ _ _
  have hh : readField T (lap_cont (plus f g)) =
      readField T (lap_cont f) + readField T (lap_cont g) := by
    rw [← read_add T (lap_cont f) (lap_cont g)]
    apply Lp.ext
    filter_upwards [read_ae T (lap_cont (plus f g)),read_ae T ((lap_cont f).add (lap_cont g))] with x ha hb
    exact ha.trans ((congrFun he x).trans hb.symm)
  have hc := read_add T f.cont g.cont
  change readField T (plus f g).cont = _ at hc
  rw [imageD,imageD,imageD,hh,hc,smul_add]
  abel

theorem image_times (m r : ℝ) (T : Board d h C N ι σ) (f : Field d) :
    imageD m T (times r f) = r • imageD m T f := by
  have he : lap (times r f) = r • lap f := by
    funext x
    rw [lap,Pi.smul_apply,lap,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_smul_right _ _ _
  have hh : readField T (lap_cont (times r f)) = r • readField T (lap_cont f) := by
    rw [← read_smul T r (lap_cont f)]
    apply Lp.ext
    filter_upwards [read_ae T (lap_cont (times r f)),read_ae T ((continuous_const (y:=r)).smul (lap_cont f))] with x ha hb
    exact ha.trans ((congrFun he x).trans hb.symm)
  have hc := read_smul T r f.cont
  change readField T (times r f).cont = _ at hc
  rw [imageD,imageD,hh,hc,smul_sub,smul_comm m]

def source (E : Axes d) (D : Form T B A) (m : ℝ) : Submodule ℝ (Lp ℝ 2 (baseVol T)) where
  carrier := {x | ∃ (f : Field d), Test E f.u ∧ smoothPair T f ∈ zeroSpace T ∧ imageD m T f = x}
  zero_mem' := by
    refine ⟨blank d,⟨contDiff_const,fun _ _ _ => rfl,?_⟩,?_,?_⟩
    · intro _ j x _
      rw [dx_diag]
      simp [blank,curvature]
    · rw [← D.domain]
      exact ⟨0,by simp only [map_zero]; exact (congrArg Prod.fst (jet_blank T)).symm⟩
    rw [imageD,read_zero T (blank d).cont (fun _ => rfl),smul_zero,
      read_zero T (lap_cont _) (fun _ => by simp [lap,curvature,blank]),sub_zero]
  add_mem' := by
    rintro x y ⟨f,hf,hz,rfl⟩ ⟨g,hg,ht,rfl⟩
    refine ⟨plus f g,hf.plus hg,?_,image_plus _ _ _ _⟩
    rw [← D.domain] at hz ht ⊢
    obtain ⟨v,hv⟩ := hz
    obtain ⟨w,hw⟩ := ht
    refine ⟨v+w,?_⟩
    simp only [map_add,← Prod.mk_add_mk,hv,hw]
    exact (congrArg Prod.fst (jet_plus T f g)).symm
  smul_mem' := by
    rintro r x ⟨f,hf,hz,rfl⟩
    refine ⟨times r f,hf.scale r,?_,image_times _ _ _ _⟩
    rw [← D.domain] at hz ⊢
    obtain ⟨v,hv⟩ := hz
    refine ⟨r • v,?_⟩
    simp only [map_smul,← Prod.smul_mk,hv]
    exact (congrArg Prod.fst (jet_times T r f)).symm

#print axioms source

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
