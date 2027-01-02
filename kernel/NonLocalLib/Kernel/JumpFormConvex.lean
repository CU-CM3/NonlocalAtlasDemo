module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormScale
public import NonLocalLib.Kernel.JumpFormSupport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interior segments of the energy sublevel
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

def mix (u v : Space μ) (t : ℝ) := (1-t) • u+t • v

theorem mix_energy (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) (hu : u ∈ disk μ Ω k)
    (hv : v ∈ disk μ Ω k) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    mix u v t ∈ disk μ Ω k ∧ energy k (mix u v t) =
      (1-t)^2*energy k u + 2*(1-t)*t*form k u v + t^2*energy k v := by
  let F := fun z => (1-t)^2*integrand k u z + 2*(1-t)*t*product k u v z + t^2*integrand k v z
  have h : (mix u v t : X → ℝ) =ᵐ[μ] fun x => (1-t)*u x+t*v x := by
    filter_upwards [Lp.coeFn_add ((1-t) • u) (t • v),Lp.coeFn_smul (1-t) u,Lp.coeFn_smul t v]
      with x he hx hy
    rw [mix,he,Pi.add_apply,hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have h₁ : integrand k (mix u v t) =ᵐ[μ.prod μ] F := by
    filter_upwards [change k h] with z he
    rw [he]
    unfold F product integrand
    ring
  have hp := pairing hm hk hu.1 hv.1
  have hf : Integrable F (μ.prod μ) :=
    ((hu.1.2.const_mul _).add (hp.const_mul _)).add (hv.1.2.const_mul _)
  have he : energy k (mix u v t) =
      (1-t)^2*energy k u + 2*(1-t)*t*form k u v + t^2*energy k v := by
    rw [energy,integral_congr_ae h₁]
    unfold F
    have hi : Integrable (fun z => (1-t)^2*integrand k u z + 2*(1-t)*t*product k u v z)
        (μ.prod μ) := (hu.1.2.const_mul _).add (hp.const_mul _)
    rw [integral_add hi (hv.1.2.const_mul _),
      integral_add (hu.1.2.const_mul _) (hp.const_mul _)]
    simp only [energy,form,integral_const_mul]
  refine ⟨⟨⟨?_,hf.congr h₁.symm⟩,?_⟩,he⟩
  · filter_upwards [hu.1.1,hv.1.1,h] with x hx hy he' h₀
    simp [he',hx h₀,hy h₀]
  · have hq : energy k (mix u v t) ≤ (1-t)*energy k u+t*energy k v := by
      rw [energy,energy,energy,integral_congr_ae h₁,← integral_const_mul,← integral_const_mul,
        ← integral_add (hu.1.2.const_mul _) (hv.1.2.const_mul _)]
      apply integral_mono hf ((hu.1.2.const_mul _).add (hv.1.2.const_mul _))
      intro z
      simp only [Pi.add_apply,F,product,integrand]
      linarith only [mul_nonneg (mul_nonneg (mul_nonneg ht.le (sub_pos.mpr ht').le)
        (sq_nonneg ((u z.1-u z.2)-(v z.1-v z.2)))) (hk z)]
    linarith only [hq,mul_le_mul_of_nonneg_left hu.2 (sub_pos.mpr ht').le,
      mul_le_mul_of_nonneg_left hv.2 ht.le]

end NonLocalLib.Kernel.JumpForm
