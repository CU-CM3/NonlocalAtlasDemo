module

public import NonLocalLib.Kernel.RegionField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weak and classical Neumann conditions for constant fields

An integration by parts inside the region identifies the weak gradient.
The smooth extension has zero derivative on the entire ambient space,
including at every boundary point in every normal direction.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

variable (D : Region d)

theorem integral_partial (i : Fin d) {f : Ambient d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D.domain) :
    ∫ x, partialAt i f x ∂vol D = 0 := by
  have hk := HasCompactSupport.of_support_subset_isCompact hc.isCompact (partial_support i)
  have hi : Integrable (partialAt i f) volume :=
    (partial_cont hf i).integrable_of_hasCompactSupport hk
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Ambient d => (1:ℝ)) (g := f) (v := dir i) (μ := volume)
    (by simp) (by simp only [one_mul]; exact hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  rw [vol,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa [partialAt] using he
  exact support_subset_iff'.mp ((partial_support i).trans hs)

theorem grad_const (r : ℝ) : (grad D).test (Const (vol D) r) 0 := by
  intro i a b h
  obtain ⟨f,hf,hc,hs,_,hb⟩ := h.smooth
  change ⟪Const (vol D) r,b⟫ = -⟪(0 : Field D),a⟫
  have he : (fun x => ⟪Const (vol D) r x,b x⟫) =ᵐ[vol D] fun x => r * partialAt i f x := by
    filter_upwards [const_ae (vol D) r,hb] with x hx hy
    rw [hx,hy,Real.inner_apply]
  rw [L2.inner_def,integral_congr_ae he,integral_const_mul,integral_partial D i hf hc hs,
    mul_zero,inner_zero_left,neg_zero]

def Second (p : Vector D) (b : Fin d → Vector D) := ∀ i, (grad D).test (p i) (b i)
def lap (b : Fin d → Vector D) : Field D := ∑ i, (b i) i

def Neumann (u : Field D) (p : Vector D) (b : Fin d → Vector D) : Prop :=
  (grad D).test u p ∧ Second D p b ∧
  ∀ v q, (grad D).test v q → ⟪p,q⟫ = -⟪lap D b,v⟫

theorem neumann_constant (r : ℝ) : Neumann D (Const (vol D) r) 0 0 := by
  refine ⟨grad_const D r,?_,?_⟩
  · intro i
    change (grad D).test 0 0
    have hg := grad_const D 0
    rw [const_smul,zero_smul] at hg
    exact hg
  intro v q _
  simp [lap]

theorem classical_normal (r : ℝ) :
    ∃ f : Ambient d → ℝ, (⇑(Const (vol D) r) =ᵐ[vol D] f) ∧ ContDiff ℝ 2 f ∧
      ∀ x ∈ frontier D.domain, ∀ n : Ambient d, fderiv ℝ f x n = 0 :=
  ⟨fun _ => r,const_ae _ _,contDiff_const,fun _ _ _ => by simp⟩

end NonLocalLib.Kernel.RegionField
