module

public import NonLocalLib.Application.A7
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The real L¹ generator on the whole space

Complexifying the actual convolution by a real integrable kernel
intertwines the two Cauchy evolutions. No decay, symmetry, sign or
moment conditions are needed for this step.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}

open NonLocalLib.Kernel.Convolution
open scoped _root_.Convolution
open ContinuousLinearMap

abbrev State (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :=
  Lp ℝ 1 (volume : Measure X)

def insert : State X →L[ℝ] Density X := Complex.ofRealCLM.compLpL 1 volume
def realPart : Density X →L[ℝ] State X := Complex.reCLM.compLpL 1 volume

theorem insert_ae (f : State X) : ∀ᵐ x ∂volume, insert f x = (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

theorem part_ae (f : Density X) : ∀ᵐ x ∂volume, realPart f x = (f x).re :=
  Complex.reCLM.coeFn_compLpL f

def complexify (J : X → ℝ) (x : X) : ℂ := J x

theorem embed_integrable (hj : Integrable J) : Integrable (complexify J) :=
  hj.ofReal

def rate (hj : Integrable J) : State X →L[ℝ] State X :=
  realPart.comp ((generator (embed_integrable hj)).comp insert)

theorem spatial (hj : Integrable J) (f : State X) :
    ∀ᵐ x ∂volume, generator (embed_integrable hj) (insert f) x =
      (((∫ y, J (x-y) * f y) - f x : ℝ) : ℂ) := by
  let g := embed_integrable hj
  filter_upwards [Lp.coeFn_sub (act g (insert f)) (insert f),
    act_ae g (insert f),insert_ae f] with x he hc hx
  change (act g (insert f) - insert f) x = _
  rw [he,Pi.sub_apply,hc,hx,Complex.ofReal_sub]
  congr 1
  rw [convolution_congr (mul ℂ ℂ) (EventuallyEq.rfl (f:=complexify J))
    (show ⇑(insert f) =ᵐ[volume] fun y => (f y : ℂ) from insert_ae f), convolution_def,
    ← integral_sub_left_eq_self (μ:=volume) (fun y => J (x-y) * f y) x,
    ← integral_complex_ofReal]
  simp only [mul_apply',complexify,sub_sub_cancel,Complex.ofReal_mul]

theorem rate_ae (hj : Integrable J) (f : State X) :
    ∀ᵐ x ∂volume, rate hj f x = (∫ y, J (x-y) * f y) - f x := by
  filter_upwards [spatial hj f,part_ae (generator (embed_integrable hj) (insert f))]
    with x hx he
  change realPart (generator (embed_integrable hj) (insert f)) x = _
  rw [he,hx,Complex.ofReal_re]

theorem lift_rate (hj : Integrable J) (f : State X) :
    insert (rate hj f) = generator (embed_integrable hj) (insert f) := by
  apply Lp.ext
  filter_upwards [spatial hj f,rate_ae hj f,insert_ae (rate hj f)] with x he hg hi
  rw [he,hi,hg]

#print axioms spatial
#print axioms lift_rate

end NonLocalLib.Application.A7.Fifth
