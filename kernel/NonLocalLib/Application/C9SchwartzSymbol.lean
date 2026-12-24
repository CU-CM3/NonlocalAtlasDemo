module

public import NonLocalLib.Application.C9SchwartzJumps
public import NonLocalLib.Application.C10PotentialDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal Convolution

namespace NonLocalLib.Application.C9

variable {n : ℕ} {s : ℝ} {u : Space n → ℝ}

local notation "R" => Space n

open NonLocalLib.Kernel
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Increment
open scoped FourierTransform Real SchwartzMap

/-- Analytic Fourier symbol on the full real Schwartz class.  The
value at the origin is proved directly from the zero plane wave. -/
theorem real_symbol [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℝ))
    (ξ v : R) : 𝓕 (component (C10.grad s f) v) ξ =
      Complex.I * dual s ‖ξ‖ * ⟪ξ,v⟫ * 𝓕 (toC f) ξ := by
  have hi := schwartzIncrement hs lt f
  have hf : Integrable (⇑f) := SchwartzMap.integrable _
  let F := fun x z => phase ξ x * component (increment s f x) v z
  have hit : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h' := (hi.const_inner (𝕜:=ℝ) v).ofReal (𝕜:=ℂ)
    refine h'.mono (((phaseContinuous ξ).comp continuous_fst).aestronglyMeasurable.mul h'.1) ?_
    filter_upwards with p
    simp only [F,Function.uncurry,norm_mul,phaseNorm,one_mul,component]
    exact le_rfl
  have he : ∀ᵐ x ∂volume, phase ξ x * component (C10.grad s f) v x = ∫ z, F x z := by
    filter_upwards [hi.prod_right_ae] with x hx
    change Integrable (increment s f x) at hx
    simp only [F,component,integral_const_mul,integral_complex_ofReal,integral_inner hx]
    rfl
  have h1 : Integrable (fun z => (direct n s ‖z‖ : ℂ) *
      (plane ξ v z * 𝓕 (toC f) ξ)) := by
    exact hit.integral_prod_right.congr (ae_of_all _ (symbolSlice s hf ξ v))
  rw [← phaseIntegral,integral_congr_ae he,integral_integral_swap hit]
  refine (integral_congr_ae (ae_of_all _ (symbolSlice s hf ξ v))).trans ?_
  by_cases h : ξ = 0
  · simp [h,plane,phase]
  exact kernelMoment hs lt h v _ h1

def realPart (f : 𝓢(R,ℂ)) : 𝓢(R,ℝ) := SchwartzMap.postcompCLM Complex.reCLM f

def imagPart (f : 𝓢(R,ℂ)) : 𝓢(R,ℝ) := SchwartzMap.postcompCLM Complex.imCLM f

def assemble (g h : R → ℝ) (x : R) := (g x : ℂ) + Complex.I * (h x : ℂ)

theorem assemble_parts (f : 𝓢(R,ℂ)) : assemble (realPart f) (imagPart f) = ⇑f := by
  funext x
  change ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) = f x
  rw [mul_comm, Complex.re_add_im]

theorem assemble_integral {g h : R → ℝ} (a : Integrable g) (b : Integrable h) :
    Integrable (assemble g h) ∧
    (∫ x, assemble g h x) = (∫ x, g x : ℝ) + Complex.I * (∫ x, h x : ℝ) := by
  have left : Integrable (fun x => (g x : ℂ)) := a.ofReal
  have right : Integrable (fun x => Complex.I * (h x : ℂ)) := (b.ofReal (𝕜:=ℂ)).const_mul Complex.I
  refine ⟨left.add right,?_⟩
  unfold assemble
  rw [integral_add left right,integral_const_mul,integral_complex_ofReal,
    integral_complex_ofReal]

theorem assemble_fourier {g h : R → ℝ} (a : Integrable g) (b : Integrable h) (ξ : R) :
    𝓕 (assemble g h) ξ = 𝓕 (toC g) ξ + Complex.I * 𝓕 (toC h) ξ := by
  have l : Integrable (toC g) := a.ofReal
  have r : Integrable (toC h) := b.ofReal
  have eq x : phase ξ x * assemble g h x =
      phase ξ x * toC g x + Complex.I * (phase ξ x * toC h x) := by
    unfold assemble toC
    ring
  simp_rw [← phaseIntegral,eq]
  rw [integral_add (phaseInt ξ l) ((phaseInt ξ r).const_mul _),integral_const_mul]

/-- Physical convolution with I_{1-s}, for complex inputs. -/
def cPotential (s : ℝ) (f : R → ℂ) (x : R) :=
  ∫ y, (riesz n s (gammaRiesz n (1-s)) (x-y) : ℂ) * f y

theorem real_pair [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℝ)) :
    ∀ᵐ x ∂volume,
      let row := fun y => riesz n s (gammaRiesz n (1-s)) (x-y) * f y
      Integrable row ∧ (∫ y, row y) = potential s f x := by
  have i : Integrable (⇑f) := SchwartzMap.integrable _
  filter_upwards [(potentialLocal hs lt i).2] with x h
  intro row
  have eq : row = fun y => factor n s * (C10.Inversion.riesz s (x-y) • f y) := by
    funext y
    simp only [row,riesz,factor_eq hs,C10.Inversion.riesz,smul_eq_mul,
      show -((n:ℝ)-1+s) = 1-(n:ℝ)-s by ring,mul_assoc]
  rw [eq,integral_const_mul,potential_eq hs]
  exact ⟨h.const_mul _,rfl⟩

theorem cPotential_ae [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℂ)) :
    ∀ᵐ x ∂volume, Integrable (fun y => (riesz n s (gammaRiesz n (1-s)) (x-y) : ℂ) * f y) ∧
      cPotential s f x = assemble (potential s (realPart f)) (potential s (imagPart f)) x := by
  filter_upwards [real_pair hs lt (realPart f),real_pair hs lt (imagPart f)] with x h j
  obtain ⟨i,e⟩ := assemble_integral h.1 j.1
  let k := fun y => riesz n s (gammaRiesz n (1-s)) (x-y)
  have eq (y) : (k y : ℂ) * f y = assemble (fun t => k t * realPart f t)
      (fun t => k t * imagPart f t) y := by
    have a : f y = assemble (realPart f) (imagPart f) y :=
      congrFun (assemble_parts f).symm y
    rw [a]
    simp only [assemble,Complex.ofReal_mul]
    ring
  change Integrable (fun y => (k y : ℂ) * f y) ∧ (∫ y, (k y : ℂ) * f y) = _
  simp_rw [eq]
  rw [e,h.2,j.2]
  exact ⟨i,rfl⟩

/-- Directed fractional derivative, represented by an integrable field
on the two real components of the complex input. -/
def derivativeField (s : ℝ) (f : 𝓢(R,ℂ)) (v : R) :=
  assemble (fun x => ⟪v,C10.grad s (realPart f) x⟫)
    (fun x => ⟪v,C10.grad s (imagPart f) x⟫)

theorem derivative_mem [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℝ)) (v : R) :
    Integrable (fun x => ⟪v,C10.grad s f x⟫) :=
  (integrable_gradient (schwartzIncrement hs lt f)).const_inner (𝕜:=ℝ) v

theorem complex_mem [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℂ)) (v : R) :
    Integrable (derivativeField s f v) :=
  (assemble_integral (derivative_mem hs lt _ _) (derivative_mem hs lt _ _)).1

theorem real_tests [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℂ)) (v : R)
    {ψ : R → ℝ} (h : ContDiff ℝ ∞ ψ) (c : HasCompactSupport ψ) :
    Integrable (fun x => cPotential s f x * (fderiv ℝ ψ x v : ℂ)) ∧
    Integrable (fun x => derivativeField s f v x * (ψ x : ℂ)) ∧
    (∫ x, derivativeField s f v x * (ψ x : ℂ)) =
      -(∫ x, cPotential s f x * (fderiv ℝ ψ x v : ℂ)) := by
  obtain ⟨a,b,e⟩ := action_gradient hs lt (realPart f) v h c
  obtain ⟨A,B,E⟩ := action_gradient hs lt (imagPart f) v h c
  obtain ⟨p,q⟩ := assemble_integral a A
  obtain ⟨m,n'⟩ := assemble_integral b B
  let F := assemble (fun x => potential s (realPart f) x * fderiv ℝ ψ x v)
    (fun x => potential s (imagPart f) x * fderiv ℝ ψ x v)
  let G := assemble (fun x => ⟪v,C10.grad s (realPart f) x⟫ * ψ x)
    (fun x => ⟪v,C10.grad s (imagPart f) x⟫ * ψ x)
  have pEq : (fun x => cPotential s f x * (fderiv ℝ ψ x v : ℂ)) =ᵐ[volume] F := by
    filter_upwards [cPotential_ae hs lt f] with x hx
    rw [hx.2]
    simp only [F,assemble,Complex.ofReal_mul]
    ring
  have mEq : (fun x => derivativeField s f v x * (ψ x : ℂ)) = G := by
    funext x
    simp only [derivativeField,G,assemble,Complex.ofReal_mul]
    ring
  rw [mEq,integral_congr_ae pEq]
  refine ⟨p.congr pEq.symm,m,?_⟩
  unfold F G
  rw [q,n',← e,← E,fractionalAction,fractionalAction]
  simp only [Complex.ofReal_neg]
  ring

theorem complex_symbol [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℂ)) (ξ v : R) :
    𝓕 (derivativeField s f v) ξ =
      Complex.I * dual s ‖ξ‖ * ⟪ξ,v⟫ * 𝓕 (⇑f) ξ := by
  have b : 𝓕 (⇑f) ξ =
      𝓕 (toC (realPart f)) ξ + Complex.I * 𝓕 (toC (imagPart f)) ξ := by
    rw [← assemble_parts f]
    exact assemble_fourier (SchwartzMap.integrable _) (SchwartzMap.integrable _) _
  rw [b,derivativeField,assemble_fourier (derivative_mem hs lt _ _) (derivative_mem hs lt _ _)]
  change 𝓕 (component (C10.grad s (realPart f)) v) ξ +
      Complex.I * 𝓕 (component (C10.grad s (imagPart f)) v) ξ = _
  rw [real_symbol hs lt,real_symbol hs lt]
  ring

end NonLocalLib.Application.C9
