module

public import NonLocalLib.Application.E6JetsPhysical
public import NonLocalLib.Application.E6JetsSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The full time integral in (3.6)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}


open E6TimePairing Spectral

variable {Φ : ℝ × (E × ℝ) → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] in
theorem time_bounds (hk : HasCompactSupport Φ) (hp : ∀ z ∈ tsupport Φ, 0 < z.1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (∀ t, t ∉ Ioo a b → ∀ z, Φ (t,z) = 0) ∧
      (∀ t, t ∉ Ioo a b → ∀ x, dt (ground Φ) t x = 0) := by
  let K := insert (1:ℝ) (Prod.fst '' tsupport Φ)
  have hc : IsCompact K := (IsCompact.image hk continuous_fst).insert _
  have hK : (1:ℝ) ∈ K := mem_insert _ _
  obtain ⟨c,hc'⟩ := hc.exists_isLeast ⟨1,hK⟩
  obtain ⟨d,hd'⟩ := hc.exists_isGreatest ⟨1,hK⟩
  have cp : 0 < c := by
    rcases hc'.1 with rfl|⟨z,hz,rfl⟩
    · exact zero_lt_one
    exact hp _ hz
  have hi : K ⊆ Ioo (c/2) (d+1) := fun x hx =>
    ⟨(half_lt_self cp).trans_le (hc'.2 hx),(hd'.2 hx).trans_lt (lt_add_one d)⟩
  have hs : tsupport (ground Φ) ⊆ Prod.fst ⁻¹' K := by
    apply closure_minimal _ (hc.isClosed.preimage continuous_fst)
    exact fun z hz => Or.inr ⟨(z.1,z.2,0),subset_tsupport _ hz,rfl⟩
  refine ⟨c/2,d+1,half_pos cp,(hi hK).1.trans (hi hK).2,?_,?_⟩
  · exact fun t ht z => not_not.mp fun hz =>
      ht (hi (Or.inr ⟨(t,z),subset_tsupport _ hz,rfl⟩))
  intro t ht x
  have hn : (t,x) ∉ tsupport (ground Φ) := fun hz => ht (hi (hs hz))
  rw [dt,fderiv_of_notMem_tsupport ℝ hn,zero_apply]

omit [Nontrivial E] in
theorem gradient_zero {Z : Layer.Dir E hσ} (h : Gradient hσ F Z)
    (hz : ∀ z, F z = 0) : Z = 0 := by
  have he : F = fun _ => 0 := funext hz
  subst F
  apply Subtype.ext
  apply ext_field
  intro i
  have hi : read i (0 : E5Physical.Field E) = 0 := by cases i <;> rfl
  change _ =ᵐ[cylinder E] ⇑(read i (0 : E5Physical.Field E))
  rw [hi]
  apply (h i).trans
  refine EventuallyEq.trans (Eventually.of_forall ?_) (Lp.coeFn_zero ℝ 2 (cylinder E)).symm
  intro z
  change Column.weight σ z.2 * fderiv ℝ (fun _ : E × ℝ => (0:ℝ)) z (basis E i) = 0
  rw [(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).fderiv,zero_apply,mul_zero]

theorem extend_time {a b : ℝ} {g : ℝ → ℝ} (ha : 0 < a)
    (hi : IntegrableOn g (Ioc a b) volume) (hz : ∀ t, t ∉ Ioo a b → g t = 0) :
    IntegrableOn g (Ioi 0) volume ∧ (∫ t in Ioi (0:ℝ), g t) = ∫ t in Ioc a b, g t := by
  have hs : Function.support g ⊆ Ioc a b := fun t ht => Ioo_subset_Ioc_self
    (not_not.mp (fun h => ht (hz t h)))
  have ho : Function.support g ⊆ Ioi 0 := fun t ht => ha.trans (hs ht).1
  rw [integrableOn_iff_integrable_of_support_subset ho,setIntegral_eq_integral_of_forall_compl_eq_zero
    (show ∀ t, t ∉ Ioi (0:ℝ) → g t = 0 from fun t h => not_not.mp fun he => h (ho he)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (show ∀ t, t ∉ Ioc a b → g t = 0 from fun t h => not_not.mp fun he => h (hs he))]
  exact ⟨(integrableOn_iff_integrable_of_support_subset hs).mp hi,rfl⟩

def Equation (hσ : σ ∈ Ioo (0:ℝ) 2)
    (U : ℝ≥0 → State E) (H : ℝ → Layer.Dir E hσ) :=
  ∀ Φ : ℝ × (E × ℝ) → ℝ, ContDiff ℝ 1 Φ → HasCompactSupport Φ →
    (∀ z ∈ tsupport Φ, 0 < z.1) →
    ∃ Z : ℝ → Layer.Dir E hσ, (∀ t, Gradient hσ (slice Φ t) (Z t)) ∧
      IntegrableOn (fun t => lin volume (dt (ground Φ) t) (U t.toNNReal)) (Ioi (0:ℝ)) volume ∧
      IntegrableOn (fun t => ⟪H t,Z t⟫) (Ioi (0:ℝ)) volume ∧
      (∫ t in Ioi (0:ℝ), lin volume (dt (ground Φ) t) (U t.toNNReal)) =
      Clock.mu σ * (∫ t in Ioi (0:ℝ), ⟪H t,Z t⟫)

omit [Nontrivial E] in
theorem equation {U : ℝ≥0 → State E} {H : ℝ → Layer.Dir E hσ}
    (h : ∀ a b, 0 < a → a ≤ b → TestEquation hσ a b U H) : Equation hσ U H := by
  intro Φ hd hk hp
  obtain ⟨a,b,ha,hab,hz,ht⟩ := time_bounds hk hp
  obtain ⟨Z,hZ,hl,hr,he⟩ := h a b ha hab.le Φ hd hk hz
  obtain ⟨hl',hle⟩ := extend_time ha hl (by
    intro t ht'
    simp only [lin,ht t ht',mul_zero,integral_zero])
  obtain ⟨hr',hre⟩ := extend_time ha hr (by
    intro t ht'
    rw [gradient_zero (hZ t) (hz t ht'),inner_zero_right])
  exact ⟨Z,hZ,hl',hr',hle.trans (he.trans (congrArg (Clock.mu σ * ·) hre.symm))⟩

#print axioms equation
#print axioms time_bounds
#print axioms gradient_zero
#print axioms extend_time

end Jets

end NonLocalLib.Application.E6Continue
