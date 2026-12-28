module

public import NonLocalLib.Kernel.SliceNeighborhood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A continuous primitive plus a single step on a neighborhood of any slice point -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

variable {R : Derivative D u}

theorem Near.representation (H : Near R t A B) (hu : IntegrableOn u D) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioo A B),
      u x = primitive R.g A x + c + stepAt t (R.size t) x := by
  have hab := H.mem.1.trans H.mem.2
  have hu' := hu.mono_set (Ioo_subset_Icc_self.trans H.inside)
  have hp := primitive_integrable R.g hab
  have hs := stepAt_integrable t (R.size t) A B
  let w (x : ℝ) := u x - primitive R.g A x - stepAt t (R.size t) x
  have hw : IntegrableOn w (Ioo A B) := (hu'.sub hp).sub hs
  suffices ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioo A B), w x = c by
    obtain ⟨c,hc⟩ := this
    refine ⟨c,?_⟩
    filter_upwards [hc] with x hx
    unfold w at hx
    linarith only [hx]
  apply constant_of_tests H.mem hw
  intro v hv hz hm
  obtain ⟨q,hd,hq⟩ := compact_primitive H.inside hv hz (by
    rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo,hm])
  subst v
  have hl := hq A (by simp)
  have hr := hq B (by simp)
  have h₀ := H.identity q hq hz
  have h₁ := primitive_test_open R.g q hab hl hr
  have h₂ := stepAt_test q H.mem hr (R.size t)
  have hi {g : ℝ → ℝ} (h : IntegrableOn g (Ioo A B)) :
      IntegrableOn (fun x => g x*q.d x) (Ioo A B) :=
    h.mul_continuousOn_of_subset hv.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  simp only [w,sub_mul]
  have hk : Integrable (fun x => u x*q.d x-primitive R.g A x*q.d x)
      (volume.restrict (Ioo A B)) := (hi hu').sub (hi hp)
  rw [integral_sub hk (hi hs),integral_sub (hi hu') (hi hp)]
  linarith only [h₀,h₁,h₂]

theorem Near.density (H : Near R t A B) :
    ∀ᵐ x ∂volume.restrict (Ioo A B), HasDerivAt (primitive R.g A) (R.g x) x := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(density_interval R.g A B).ae_hasDerivAt_integral] with x hx hy
  exact hx (by rw [uIcc_of_le (H.mem.1.trans H.mem.2).le]; exact Ioo_subset_Icc_self hy)
    A (by simp)

#print axioms Near.representation
#print axioms Near.density
end NonLocalLib.Kernel.SliceLimit
