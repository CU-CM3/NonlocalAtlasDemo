module

public import NonLocalLib.Kernel.FinitePhase
public import NonLocalLib.Kernel.DirectionalMass
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real scalar fields on a bounded Euclidean region

We use restricted Lebesgue measure without dividing by the volume.
Interior C¹ probes with compact support specify all distributional
first derivatives. No boundary condition is imposed on those probes
beyond compact containment.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

structure Region (d : ℕ) where
  domain : Set (Ambient d)
  top : IsOpen domain
  bounded : Bornology.IsBounded domain
  populated : domain.Nonempty

def ballRegion (d : ℕ) : Region d :=
  ⟨ball 0 1,isOpen_ball,isBounded_ball,⟨0,mem_ball_self zero_lt_one⟩⟩

variable (D : Region d)

def vol := (volume : Measure (Ambient d)).restrict D.domain

instance finite : IsFiniteMeasure (vol D) := by
  exact ⟨by simp only [vol,Measure.restrict_apply MeasurableSet.univ,univ_inter]
            exact D.bounded.measure_lt_top⟩

instance nonzero : NeZero (vol D) := by
  have hp : 0 < volume D.domain := D.top.measure_pos volume D.populated
  exact ⟨fun h => hp.ne' (by simpa [vol] using congrArg (fun μ : Measure (Ambient d) => μ univ) h)⟩

abbrev Field (D : Region d) := H (vol D)
abbrev Vector (D : Region d) := PiLp 2 (fun _ : Fin d => Field D)

def dir (i : Fin d) := (EuclideanSpace.single i 1 : Ambient d)
def partialAt (i : Fin d) (f : Ambient d → ℝ) (x : Ambient d) := fderiv ℝ f x (dir i)

structure Probe (i : Fin d) (a b : Field D) : Prop where
  smooth : ∃ f : Ambient d → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
    tsupport f ⊆ D.domain ∧ (⇑a =ᵐ[vol D] f) ∧ (⇑b =ᵐ[vol D] partialAt i f)

def grad : Grad (vol D) (Vector D) where
  test u p := ∀ i a b, Probe D i a b → ⟪u,b⟫ = -⟪p i,a⟫
  sub := by
    intro u v p q hu hv i a b hab
    change ⟪u-v,b⟫ = -⟪p i-q i,a⟫
    rw [inner_sub_left,inner_sub_left,hu i a b hab,hv i a b hab]
    ring

theorem partial_cont {f : Ambient d → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (partialAt i f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem partial_support {f : Ambient d → ℝ} (i : Fin d) :
    Function.support (partialAt i f) ⊆ tsupport f := by
  intro x hx
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro h
  exact hx (DFunLike.congr_fun (show fderiv ℝ f x = 0 from h) (dir i))

theorem tests (i : Fin d) {f : Ambient d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D.domain) :
    ∃ a b, Probe D i a b ∧ (⇑a =ᵐ[vol D] f) ∧ (⇑b =ᵐ[vol D] partialAt i f) := by
  have ha : MemLp f 2 (vol D) := hf.continuous.memLp_of_hasCompactSupport hc
  have hk := HasCompactSupport.of_support_subset_isCompact hc.isCompact (partial_support i)
  have hb : MemLp (partialAt i f) 2 (vol D) := (partial_cont hf i).memLp_of_hasCompactSupport hk
  exact ⟨ha.toLp _,hb.toLp _,⟨f,hf,hc,hs,ha.coeFn_toLp,hb.coeFn_toLp⟩,
    ha.coeFn_toLp,hb.coeFn_toLp⟩

end NonLocalLib.Kernel.RegionField
