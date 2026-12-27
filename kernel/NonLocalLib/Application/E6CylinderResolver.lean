module

public import NonLocalLib.Application.E6CylinderDense
public import NonLocalLib.Application.E6EulerFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scaled elliptic step and its comparison law
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

open NonLocalLib.Kernel SignTest
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {h B c : ℝ} {U V : chamber μ Ω hσ}
  {f g r s : E → ℝ}

open OrderGap ImplicitFlow E6StepMoment
variable [Nontrivial E] {hb : Bornology.IsBounded Ω} {m : ℝ}

open E6Mild (Resolver)
open ContractiveExtension (bounded directed)
open E6Continue.Clock (mu mu_pos)

def mixed {X : Type*} [MeasurableSpace X] {ν : Measure X} (a : ℝ) (u f : Lp ℝ 1 ν) :=
  (1-a) • u + a • f

/-- Two scaled elliptic steps sharing the same effective time step. -/
structure Compare {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (J : Resolver ν) : Prop where
  order : ∀ h > 0, ∀ f g : bounded ν, directed (J h f).val (J h g).val ≤ directed f.val g.val
  bound : ∀ h > 0, ∀ f : bounded ν, ∀ B ≥ 0, Cap ν f.val B → Cap ν (J h f).val B
  change : ∀ h k : ℝ, 0 < h → 0 < k → ∀ a b : ℝ, 0 < a → a*h = b*k →
    ∀ f g : bounded ν, dist (J h f).val (J k g).val ≤
      dist (mixed a (J h f).val f.val) (mixed b (J k g).val g.val)

def Resolves (μ : Measure E) [μ.IsAddHaarMeasure] (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (m : ℝ) (J : Resolver (μ.restrict Ω))
    (Z : ℝ → bounded (μ.restrict Ω) → chamber μ Ω hσ) : Prop :=
  ∀ h > 0, ∀ f, Weak hb m (h * mu σ) f.val (Z h f) ∧
    ⇑(J h f).val =ᵐ[μ.restrict Ω] response (tr μ hb hσ) m (Z h f)

theorem resolve (μ : Measure E) [μ.IsAddHaarMeasure]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    ∃ J Z, Resolves μ hb hσ m J Z := by
  have a (h : ℝ) (f : bounded (μ.restrict Ω)) :
      ∃ (u : bounded (μ.restrict Ω)) (U : chamber μ Ω hσ), 0 < h →
        Weak hb m (h * mu σ) f.val U ∧
        ⇑u.val =ᵐ[μ.restrict Ω] response (tr μ hb hσ) m U := by
    by_cases hh : 0 < h
    · have hk := mul_pos hh (mu_pos hσ)
      obtain ⟨B,hB,hb'⟩ := E6StepMoment.bound f
      obtain ⟨U,hu⟩ := exists_weak ho hb hσ hm hk (L1.integrable_coeFn _) hb'
      have he := hu.finite.coeFn_toL1
      refine ⟨⟨hu.finite.toL1 _,?_⟩,U,fun _ => ⟨hu,he⟩⟩
      apply memLp_top_of_bound (Lp.stronglyMeasurable _).aestronglyMeasurable B
      filter_upwards [he,hu.bound ho hm hk hB.le hb'] with x hx hx'
      rwa [hx,Real.norm_eq_abs]
    exact ⟨f,0,fun h' => (hh h').elim⟩
  choose J Z hJ using a
  exact ⟨J,Z,fun h hh f => hJ h f hh⟩

omit [Nontrivial E] in
theorem Weak.mix (hu : Weak hb m h g U) (a : ℝ) (u f : Lp ℝ 1 ν₀)
    (he : ⇑u =ᵐ[ν₀] response (tr μ hb hσ) m U) (hf : ⇑f =ᵐ[ν₀] g) :
    Weak hb m (a*h) (mixed a u f) U := by
  have hi := L1.integrable_coeFn (mixed a u f)
  refine ⟨hi,hu.finite,hu.finite.sub hi,fun p => ?_⟩
  rw [mul_smul,inner_smul_left_eq_smul,smul_eq_mul,← mul_neg,← hu.balance.eqn p,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add ((1-a) • u) (a • f),Lp.coeFn_smul (1-a) u,
    Lp.coeFn_smul a f,he,hf] with x hx hx₁ hx₂ hy hz
  simp only [mixed,Pi.sub_apply,hx,Pi.add_apply,hx₁,hx₂,Pi.smul_apply,smul_eq_mul,hy,hz]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Nontrivial E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem gap_congr (hf : f =ᵐ[ν₀] r) (hg : g =ᵐ[ν₀] s) : gap ν₀ f g = gap ν₀ r s := by
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  simp only [Pi.sub_apply,hx,hy]

variable {J : Resolver (μ.restrict Ω)} {Z : ℝ → bounded (μ.restrict Ω) → chamber μ Ω hσ}

theorem Resolves.compare (hJ : Resolves μ hb hσ m J Z) (ho : IsOpen Ω) (hm : 0 < m) :
    Compare J := by
  refine ⟨?_,?_,?_⟩
  · intro h hh f g
    obtain ⟨hu,hu'⟩ := hJ h hh f
    obtain ⟨hv,hv'⟩ := hJ h hh g
    rw [ContractiveExtension.integral,ContractiveExtension.integral,gap_congr hu' hv']
    exact hu.contract hv ho hm (mul_pos hh (mu_pos hσ))
  · intro h hh f B hB hf
    obtain ⟨hu,hu'⟩ := hJ h hh f
    filter_upwards [hu',hu.bound ho hm (mul_pos hh (mu_pos hσ)) hB hf] with x hx hy
    rwa [hx]
  intro h k hh hk a b ha he f g
  obtain ⟨hu,hu'⟩ := hJ h hh f
  obtain ⟨hv,hv'⟩ := hJ k hk g
  have h₁ := hu.mix a (J h f).val f.val hu' EventuallyEq.rfl
  have h₂ := hv.mix b (J k g).val g.val hv' EventuallyEq.rfl
  rw [← mul_assoc,he,mul_assoc] at h₁
  have hp : 0 < b*(k*mu σ) := by rw [← mul_assoc,← he]; exact mul_pos (mul_pos ha hh) (mu_pos hσ)
  rw [ContractiveExtension.split,ContractiveExtension.split]
  simp only [ContractiveExtension.integral,gap_congr hu' hv',gap_congr hv' hu']
  exact add_le_add (h₁.contract h₂ ho hm hp) (h₂.contract h₁ ho hm hp)

#print axioms Resolves.compare

end NonLocalLib.Application.E6Cylinder
