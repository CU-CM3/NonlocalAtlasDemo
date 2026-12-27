module

public import NonLocalLib.Application.C9DirichletPhysical
public import NonLocalLib.Application.C9DirichletExterior
public import NonLocalLib.Application.C9DirichletPoincare
public import NonLocalLib.Application.C9
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and uniqueness using all tests in the Bessel space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


theorem admissible_tests [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (v : Field n)
    (hv : Bessel s v) (he : (v : X → ℝ) =ᵐ[volume.restrict Ωᶜ] 0) :
    Admits s v ∧ ∃! V : VectorField n, Physical s v V := by
  obtain ⟨z,rfl⟩ := (image hs.le _).mp hv
  have h := admits_zero hs hl ho hb he
  have hV := (gradient hs.le z).physical hs hl h
  exact ⟨h,D n s z,hV,fun _ h' => h'.unique hV⟩

theorem weak [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (A : Lp (X →L[ℝ] X) ∞ (volume : Measure X))
    (g : Lp ℝ 2 (volume.restrict Ω))
    (φ : Field n) (hf : Bessel s φ) (hp : Admits s φ)
    (ha : 0 < a) (hell : ∀ᵐ x ∂volume, ∀ z, a * ‖z‖^2 ≤ ⟪A x z,z⟫) :
    ∃! u : Field n, Bessel s u ∧ (u : X → ℝ) =ᵐ[volume.restrict Ωᶜ] (φ : X → ℝ) ∧
      Admits s u ∧ ∃ U : VectorField n, Physical s u U ∧
        ∀ (v : Field n) (V : VectorField n), Bessel s v →
          (v : X → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 → Physical s v V →
          (∫ x, ⟪A x (U x),V x⟫) = ∫ x in Ω, g x * v x := by
  obtain ⟨w,rfl⟩ := (image hs.le _).mp hf
  obtain ⟨c,hc,hi⟩ := poincare ho hb hs hl
  obtain ⟨u,⟨he,hq⟩,huni⟩ := ellipticDirichlet Ω (J n s) (D n s) A g w ha hc hell hi
  have hu := hp.exterior hs hl ho hb he
  refine ⟨J n s u,⟨(image hs.le _).mpr ⟨u,rfl⟩,he,hu,D n s u,
    (gradient hs.le u).physical hs hl hu,?_⟩,?_⟩
  · intro v V hv hv0 hV
    obtain ⟨z,rfl⟩ := (image hs.le _).mp hv
    rw [hV.unique ((gradient hs.le z).physical hs hl (admits_zero hs hl ho hb hv0))]
    exact hq z hv0
  rintro u' ⟨hf',he',hp',U',hU',hq'⟩
  obtain ⟨y,rfl⟩ := (image hs.le _).mp hf'
  rw [hU'.unique ((gradient hs.le y).physical hs hl hp')] at hq'
  apply congrArg (J n s)
  apply huni y
  refine ⟨he',?_⟩
  intro z hz
  exact hq' (J n s z) (D n s z) ((image hs.le _).mpr ⟨z,rfl⟩) hz
    ((gradient hs.le z).physical hs hl (admits_zero hs hl ho hb hz))

end NonLocalLib.Application.C9.Dirichlet
