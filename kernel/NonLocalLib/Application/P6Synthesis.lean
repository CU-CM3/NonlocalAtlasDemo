module

public import NonLocalLib.Application.P6Coercivity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# P6 · Fourier synthesis in the closed gradient graph

Du and Tian, arXiv:1710.05119v1 (2017), §5, pp. 8–12.
The reverse domain inclusion uses actual finite Fourier sums and
simultaneous L² convergence of the fields and their gradients.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set Filter Topology NonLocalLib.Kernel.Periodic
open AddCircle (haarAddCircle fourierBasis fourierLp fourierCoeff)
open Complex (I)

local instance period_synthesis_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable {δ : ℝ} {ρ : ℝ → ℝ}

def terms (a : ℤ → ℂ) (n : ℤ) : Fields := a n • AddCircle.fourierLp 2 n
def polynomial (a : ℤ → ℂ) (s : Finset ℤ) (x : Torus) :=
  ∑ n ∈ s, a n * AddCircle.fourier n x

lemma partial_sum (a : ℤ → ℂ) (s : Finset ℤ) :
    ((∑ n ∈ s, terms a n : Fields) : Torus → ℂ) =ᵐ[haarAddCircle] polynomial a s := by
  have h (n : ℤ) : (terms a n : Torus → ℂ) =ᵐ[haarAddCircle]
      fun x => a n * AddCircle.fourier n x := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [AddCircle.coeFn_fourierLp (T := (1:ℝ)) 2 n] with x hx
    rw [Pi.smul_apply,hx,smul_eq_mul]
  refine (Lp.coeFn_finsetSum s (terms a)).trans ?_
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => hx n

lemma polynomial_smooth (a : ℤ → ℂ) (s : Finset ℤ) (j : ℕ) :
    ContDiff ℝ j (fun t : ℝ => polynomial a s (t:Torus)) := by
  simp only [polynomial,AddCircle.fourier_coe_apply]
  have hc : ContDiff ℝ j (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

def multiplied (ρ : ℝ → ℝ) (δ : ℝ) (a : ℤ → ℂ) (n : ℤ) :=
  I * factor δ (scaled ρ δ) n * a n

lemma polynomial_gradient (H : Profile ρ) (hd : 0 < δ) (a : ℤ → ℂ) (s : Finset ℤ) :
    gradient δ (scaled ρ δ) (polynomial a s) = polynomial (multiplied ρ δ a) s := by
  funext x
  unfold gradient polynomial
  rw [odd.action_sum _ _ id s a (fun n _ => H.mode_integrable hd n)]
  simp only [odd_symbol,frequency,div_one,id,multiplied,factor,sineMoment]


def coefficients (x : Fields) (n : ℤ) := AddCircle.fourierCoeff (x : Torus → ℂ) n

lemma sum_terms (x : Fields) : HasSum (terms (coefficients x)) x := by
  have h := AddCircle.fourierBasis.hasSum_repr x
  simp only [AddCircle.fourierBasis_repr,AddCircle.coe_fourierBasis] at h
  exact h

theorem graph_of_summable (H : Profile ρ) (hd : 0 < δ) (x : Fields)
    (hs : Summable (fun n => ‖multiplied ρ δ (coefficients x) n‖ ^ 2)) :
    ∃ y : Fields, (x,y) ∈ closure (testGraph δ ρ) := by
  let a := coefficients x
  let b := multiplied ρ δ a
  have hb : Memℓp b 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hs
  let y : Fields := AddCircle.fourierBasis.repr.symm (⟨b,hb⟩ : lp (fun _ : ℤ => ℂ) 2)
  have hy : coefficients y = b := by
    funext n
    unfold coefficients y
    rw [← AddCircle.fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hx : HasSum (terms a) x := sum_terms x
  have hy' : HasSum (terms b) y := by rw [← hy]; exact sum_terms y
  refine ⟨y,mem_closure_of_tendsto (hx.prodMk hy') ?_⟩
  apply Filter.Eventually.of_forall
  intro s
  refine ⟨polynomial a s,by unfold polynomial; fun_prop,polynomial_smooth a s 1,?_,?_⟩
  · simpa only [Prod.fst_sum] using partial_sum a s
  · rw [polynomial_gradient H hd]
    simpa only [Prod.snd_sum] using partial_sum b s

#print axioms graph_of_summable

end NonLocalLib.Application.P6.Scaling
