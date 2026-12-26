module

public import NonLocalLib.Application.H7ContinueMeshDirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Gradient energy of the smooth Dirichlet tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {R : Polytope d}
  {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E}

theorem DirichletTest.energy_component (f : DirichletTest R) (i : Fin d) :
    (∫ x in R.body, (f.grad x i)^2) = -(∫ x in R.body, f.value x * f.second x i i) := by
  have hg : Continuous (fun x => f.grad x i) :=
    (EuclideanSpace.proj i).continuous.comp f.grad_cont
  have h₁ : Continuous (fun x => (f.grad x i)^2) := hg.pow 2
  have h₂ : Continuous (fun x => f.value x * f.second x i i) := f.value_cont.mul (f.second_cont i i)
  rw [eq_neg_iff_add_eq_zero,← integral_add (h₁.continuousOn.integrableOn_compact R.compact)
    (h₂.continuousOn.integrableOn_compact R.compact)]
  have hd (x : Plane d) : HasDerivAt
      (fun t : ℝ => f.value (x+t • EuclideanSpace.single i 1) *
        f.grad (x+t • EuclideanSpace.single i 1) i)
      ((f.grad x i)^2+f.value x*f.second x i i) 0 := by
    have hx := (f.along x (EuclideanSpace.single i 1) 0).mul (f.partial_grad x i i)
    simp [sq,EuclideanSpace.inner_single_right] at hx ⊢
    exact hx
  refine (R.divergence i _ _ (f.value_cont.mul hg) (h₁.add h₂) hd).2.trans ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [R.flat] with x hx
  have hm : x ∈ frontier R.body := by simpa using (hx i i).self_of_nhds
  simp [f.zero x hm]

theorem DirichletTest.energy_norm (f : DirichletTest R) :
    (∫ x in R.body, ‖f.grad x‖^2) = -(∫ x in R.body, f.value x * f.laplace x) := by
  have hg (i : Fin d) : Continuous (fun x => f.grad x i) :=
    (EuclideanSpace.proj i).continuous.comp f.grad_cont
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Jet.laplace,Finset.mul_sum]
  have ha (i : Fin d) : IntegrableOn (fun x => (f.grad x i)^2) R.body :=
    ((hg i).pow 2).continuousOn.integrableOn_compact R.compact
  have hb (i : Fin d) : IntegrableOn (fun x => f.value x * f.second x i i) R.body :=
    (f.value_cont.mul (f.second_cont i i)).continuousOn.integrableOn_compact R.compact
  rw [integral_finsetSum _ (fun i _ => ha i),integral_finsetSum _ (fun i _ => hb i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => f.energy_component i

theorem Dirichlet.gradient (D : Dirichlet R S grad) (f : DirichletTest R)
    (hf : ‖D.source f‖ ≤ 1) :
    (∫ x in R.body, ‖f.grad x‖^2) ≤ ‖S‖^2 + 1 := by
  have h₀ : (∫ x in R.body, (f.value x)^2) ≤ ‖S‖^2 := by
    rw [← D.norm_sq _ f.value_cont,← D.solve]
    exact pow_le_pow_left₀ (norm_nonneg _) ((S.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf)) 2
  have h₁ : (∫ x in R.body, (f.laplace x)^2) ≤ 1 := by
    rw [← D.source_sq]
    exact pow_le_one₀ (norm_nonneg _) hf
  have ha : IntegrableOn (fun x => (f.value x)^2) R.body := ((f.value_cont.pow 2).continuousOn.integrableOn_compact R.compact)
  have hb : IntegrableOn (fun x => (f.laplace x)^2) R.body := ((f.laplace_cont.pow 2).continuousOn.integrableOn_compact R.compact)
  have hc : IntegrableOn (fun x => f.value x * f.laplace x) R.body := ((f.value_cont.mul f.laplace_cont).continuousOn.integrableOn_compact R.compact)
  rw [f.energy_norm,← integral_neg]
  refine le_trans ?_ (add_le_add h₀ h₁)
  rw [← integral_add ha hb]
  exact integral_mono hc.neg (ha.add hb) fun x => by
    change -(f.value x*f.laplace x) ≤ (f.value x)^2 + (f.laplace x)^2
    nlinarith [sq_nonneg (f.value x + f.laplace x),sq_nonneg (f.value x),sq_nonneg (f.laplace x)]

#print axioms Dirichlet.gradient

end NonLocalLib.Application.H7Continue
