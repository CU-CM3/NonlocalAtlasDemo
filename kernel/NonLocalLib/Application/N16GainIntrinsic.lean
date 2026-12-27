module

public import NonLocalLib.Application.N16GainSupported
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Restriction and the intrinsic derivative characterization on Ω
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

open C7Weighted

variable {ℓ : (C9.Space n → ℝ) → ℝ}

open C9.Dirichlet (Field trans)

def WeakDOn (Ω : Set X) (v : X) (u g : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, φ x * g x) = -(∫ x in Ω, u x * fderiv ℝ φ x v)

theorem WeakD.on_domain (h : WeakD v u g) (Ω : Set X) : WeakDOn Ω v u g := by
  intro φ hd hk he
  have hz (x : X) (hx : x ∉ Ω) : x ∉ tsupport φ := fun h => hx (he h)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (hz x hx),zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (hz x hx)]),h φ hd hk]

/-- Intrinsic double integral from Section 2 on Ω × Ω. -/
def FractionalOn (Ω : Set X) (a : ℝ) (u : X → ℝ) : Prop :=
  IntegrableOn (slab a u u) (Ω ×ˢ Ω) μ₂

/-- In the output range a < 2, we supply both the restriction and
the intrinsic conditions. The latter include every directional derivative
when a ≥ 1. For a ≤ 0 the extension alone gives the required low order. -/
structure SobolevOn (Ω : Set X) (a : ℝ) (u : X → ℝ) : Prop where
  restrict : Restriction Ω a u
  two : MemLp u 2 (volume.restrict Ω)
  low : 0 < a → a < 1 → FractionalOn Ω a u
  high : 1 ≤ a → ∀ v : X, ∃ g : X → ℝ,
    MemLp g 2 (volume.restrict Ω) ∧ WeakDOn Ω v u g ∧ (1 < a → FractionalOn Ω (a-1) g)

theorem H.restrict (hu : Basic u) (hh : H a u) (Ω : Set X) : Restriction Ω a u := by
  let U := hu.two.toLp u
  have he : (U : X → ℝ) =ᵐ[volume] u := hu.two.coeFn_toLp
  refine ⟨U,ae_restrict_of_ae he,Reg.congr hh (Lp.stronglyMeasurable _).measurable ?_⟩
  filter_upwards [C9.Dirichlet.integral_trans hu.one U he] with ξ hξ
  rw [hξ]
  rfl

variable [NeZero n]

theorem H.intrinsic (ha : a < 2) (hu : Basic u) (hh : H a u)
    (hΩ : Bornology.IsBounded Ω) (he : Supported (closure Ω) u) :
    SobolevOn Ω a u := by
  refine ⟨hh.restrict hu Ω,hu.two.restrict _,?_,?_⟩
  · intro hp hl
    exact (show Integrable (slab a u u) μ₂ from
      (gagliardo_iff hp hl hu).mpr hh).integrableOn
  intro hp v
  obtain ⟨g,hg,hw,hd⟩ := hh.weak_derivative hp hu hΩ he v
  refine ⟨g,hg.two.restrict _,hw.on_domain Ω,?_⟩
  intro h
  exact (show Integrable (slab (a-1) g g) μ₂ from
    (gagliardo_iff (sub_pos.mpr h) (by linarith) hg).mpr hd).integrableOn

#print axioms H.intrinsic

end NonLocalLib.Application.N16.Gain
