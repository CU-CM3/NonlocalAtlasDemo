module

public import NonLocalLib.Kernel.RegionDual
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Smooth interior functions in the weak Neumann graph

A derivative of a smooth compactly supported function remains a valid
interior probe. We obtain Green's formula against the full H¹ domain,
with no regularity of the test at the boundary.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

open scoped ContDiff

variable {D : Region d}

structure Interior (D : Region d) where
  fn : Ambient d → ℝ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn
  inside : tsupport fn ⊆ D.domain

namespace Interior

variable (f : Interior D)

def diff (i : Fin d) : Interior D where
  fn := partialAt i f.fn
  smooth := (f.smooth.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  compact := HasCompactSupport.of_support_subset_isCompact f.compact.isCompact (partial_support i)
  inside := (closure_minimal (partial_support i) (isClosed_tsupport _)).trans f.inside

theorem order : ContDiff ℝ 1 f.fn := f.smooth.of_le (by simp)

theorem mem : MemLp f.fn 2 (vol D) :=
  f.smooth.continuous.memLp_of_hasCompactSupport f.compact

def field : Field D := f.mem.toLp _

theorem ae : ⇑f.field =ᵐ[vol D] f.fn := f.mem.coeFn_toLp

def vector : Vector D := WithLp.toLp 2 fun i => (f.diff i).field

theorem probe (i : Fin d) : Probe D i f.field (f.vector i) :=
  ⟨f.fn,f.order,f.compact,f.inside,f.ae,(f.diff i).ae⟩

theorem pair_integral {a b : Field D} {v w : Ambient d → ℝ}
    (ha : ⇑a =ᵐ[vol D] v) (hb : ⇑b =ᵐ[vol D] w)
    (h : tsupport v ⊆ D.domain) : ⟪a,b⟫ = ∫ x, v x*w x := by
  rw [L2.inner_def,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D.domain)
    (f := fun x => v x * w x) (fun x hx => by
      rw [support_subset_iff'.mp ((subset_tsupport v).trans h) x hx,zero_mul])]
  apply integral_congr_ae
  filter_upwards [ha,hb] with x h₁ h₂
  rw [h₁,h₂,Real.inner_apply]

theorem grad : (RegionField.grad D).test f.field f.vector := by
  intro i a b h
  obtain ⟨g,hg,hc,hs,ha,hb⟩ := h.smooth
  have hf := f.order
  have hd := partial_cont hg i
  have hj := partial_cont hf i
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f.fn) (g := g) (v := dir i) (μ := volume)
    ((hj.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul hd).integrable_of_hasCompactSupport f.compact.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  change ⟪f.field,b⟫ = -⟪(f.diff i).field,a⟫
  rw [pair_integral f.ae hb f.inside,pair_integral (f.diff i).ae ha (f.diff i).inside]
  exact ht

def hessian (i : Fin d) := (f.diff i).vector

theorem neumann : Neumann D f.field f.vector f.hessian := by
  refine ⟨f.grad,fun i => (f.diff i).grad,?_⟩
  intro v p hp
  rw [lap,PiLp.inner_apply,sum_inner,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := hp i _ _ ((f.diff i).probe i)
  rw [real_inner_comm] at h
  change ⟪(f.diff i).field,p i⟫ = -⟪(f.diff i).vector i,v⟫
  rw [h,neg_neg,real_inner_comm]

end Interior

end NonLocalLib.Kernel.RegionField
