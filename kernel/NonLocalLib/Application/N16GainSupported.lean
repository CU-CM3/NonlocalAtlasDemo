module

public import NonLocalLib.Application.N16GainDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · The distributional gradient has the same support constraint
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

theorem WeakD.outside (h : WeakD v u g) (hg : MemLp g 2 volume)
    (hu : Supported (closure Ω) u) : ∀ᵐ x ∂volume, x ∉ closure Ω → g x = 0 := by
  have hi := hg.locallyIntegrable (by norm_num)
  apply isClosed_closure.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hi.locallyIntegrableOn (closure Ω)ᶜ)
  intro φ hd hk he
  simp only [smul_eq_mul,h φ hd hk]
  have hz : ∀ x, u x * fderiv ℝ φ x v = 0 := by
    intro x
    by_cases hx : x ∈ closure Ω
    · have hs : x ∉ tsupport φ := fun h => (he h) hx
      simp [fderiv_of_notMem_tsupport ℝ hs]
    rw [hu x hx,zero_mul]
  simp [hz]

theorem WeakD.integrable (h : WeakD v u g) (hg : MemLp g 2 volume)
    (hΩ : Bornology.IsBounded Ω) (hu : Supported (closure Ω) u) : Integrable g := by
  have hi := (hg.locallyIntegrable (by norm_num)).integrableOn_isCompact
    hΩ.isCompact_closure
  apply ((integrable_indicator_iff isClosed_closure.measurableSet).mpr hi).congr
  filter_upwards [h.outside hg hu] with x hx
  by_cases hx' : x ∈ closure Ω
  · rw [indicator_of_mem hx']
  rw [indicator_of_notMem hx',hx hx']

theorem H.weak_derivative (ha : 1 ≤ a) (hu : Basic u) (hh : H a u)
    (hΩ : Bornology.IsBounded Ω) (he : Supported (closure Ω) u) (v : X) :
    ∃ g : X → ℝ, Basic g ∧ WeakD v u g ∧ H (a-1) g := by
  obtain ⟨G,hG⟩ := grad_field ha hh v
  have hg := weakD_of_wave hu hG
  have hi := hg.integrable (Lp.memLp G) hΩ he
  have hb : Basic (G : X → ℝ) :=
    ⟨(Lp.stronglyMeasurable G).measurable,hi,Lp.memLp _⟩
  refine ⟨G,hb,hg,(grad_reg hh v).congr hb.continuous.measurable ?_⟩
  filter_upwards [C9.Dirichlet.integral_trans hi G EventuallyEq.rfl,hG] with ξ ht hξ
  rw [← hξ,ht]
  rfl

#print axioms H.weak_derivative

end NonLocalLib.Application.N16.Gain
