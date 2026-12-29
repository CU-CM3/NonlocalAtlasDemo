module
public import NonLocalLib.Kernel.VelocityVirial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two admissible tests control a Hilbert-space trajectory
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T h C R B M N : ℝ} {x v f df : ℝ → H} {P F G : ℝ → ℝ}

def netKinetic (x v f : ℝ → H) (t : ℝ) := ‖v t‖^2/2 - ⟪f t,x t⟫

def shiftedKinetic (x v f : ℝ → H) (t : ℝ) := netKinetic x v f t + ⟪v t,x t⟫

theorem tested_virial (hT : 0 ≤ T)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (df t) (Icc 0 T) t)
    (hd : ContinuousOn df (Icc 0 T))
    (hr : ∀ t ∈ Icc 0 T, |⟪f t,x t⟫| ≤ R ∧ |⟪df t,x t⟫| ≤ R)
    (htest : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ a : H, HasDerivAt v a t ∧
      -(M*P t) ≤ ⟪a - f t,v t⟫ ∧ -(M*P t) ≤ ⟪a - f t,v t + x t⟫) :
    AbsolutelyContinuousOnInterval (netKinetic x v f) 0 T ∧
    AbsolutelyContinuousOnInterval (shiftedKinetic x v f) 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), -(M * P t) - R ≤ deriv (netKinetic x v f) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      2*(‖v t‖^2/2) - M*P t - 2*R ≤ deriv (shiftedKinetic x v f) t) := by
  have hc : ContinuousOn v (Icc 0 T) := by simpa only [uIcc_of_le hT] using hv.continuousOn
  have acx := ac_path hT hx hc
  have acf := ac_path hT hf hd
  have hF : AbsolutelyContinuousOnInterval (netKinetic x v f) 0 T := by
    refine (((ac_norm_sq hv).const_mul (1/2)).sub (ac_pair acf acx)).congr ?_
    intro t _
    simp only [netKinetic,Pi.sub_apply]
    ring
  refine ⟨hF,hF.add (ac_pair hv acx),?_⟩
  rw [← eventually_and]
  have ha : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), t ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [htest,ha] with t ht ho
  obtain ⟨a,ha',h₁,h₂⟩ := ht
  have h : t ∈ Icc 0 T := Ioo_subset_Icc_self ho
  have dx := (hx t h).hasDerivAt (Icc_mem_nhds ho.1 ho.2)
  have dl := (hf t h).hasDerivAt (Icc_mem_nhds ho.1 ho.2)
  have dF : HasDerivAt (netKinetic x v f)
      ((2*⟪v t,a⟫)/2 - (⟪f t,v t⟫ + ⟪df t,x t⟫)) t :=
    (ha'.norm_sq.div_const 2).sub (dl.inner ℝ dx)
  have dG : HasDerivAt (shiftedKinetic x v f)
      ((2*⟪v t,a⟫)/2 - (⟪f t,v t⟫ + ⟪df t,x t⟫) + (⟪v t,v t⟫ + ⟪a,x t⟫)) t :=
    dF.add (ha'.inner ℝ dx)
  rw [dF.deriv,dG.deriv,real_inner_self_eq_norm_sq,real_inner_comm a (v t)]
  rw [inner_sub_left] at h₁
  rw [inner_add_right,inner_sub_left,inner_sub_left] at h₂
  constructor <;> linarith [abs_le.mp (hr t h).1,abs_le.mp (hr t h).2]

#print axioms tested_virial

end NonLocalLib.Kernel.Trajectory
