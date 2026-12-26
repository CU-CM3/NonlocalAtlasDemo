module

public import NonLocalLib.Application.H9ContinueErrorModal
public import NonLocalLib.Application.H9ContinueErrorTwo
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Exact powers of the time step in all derivative corrections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

def polynomialSample (τ : ℝ) (j : ℕ) (x : E) (i : ℕ) :=
  ((τ:ℂ)^j/(j.factorial:ℂ)) • ((i:ℂ)^j • x)

def subJet (τ : ℝ) (k j : ℕ) (b : ℕ → ℂ) (x : E) (i : ℕ) :=
  polynomialSample τ j x i + (τ:ℂ)^j • (start k b i • x)

def waveJet (τ : ℝ) (k j : ℕ) (b : ℕ → ℂ) (x : E) (i : ℕ) :=
  conv (ordinary k τ) (polynomialSample τ j x) i +
    (τ:ℂ)^(j-1) • (start k b i • x)

theorem polynomial_expansion (τ : ℝ) (j n : ℕ) (x : E) :
    Expansion n (fun z => ((τ:ℂ)^j/(j.factorial:ℂ)) • (moment j z • x))
      (polynomialSample τ j x) :=
  ((expansion_moment j n).apply_const x).scale _

theorem sub_jet_expansion (τ : ℝ) (k j n : ℕ) (b : ℕ → ℂ) (x : E) :
    Expansion n (fun z => (τ:ℂ)^j • (subMoment k j b z • x)) (subJet τ k j b x) := by
  have h := (polynomial_expansion τ j n x).add
    (((start_expansion k n b).apply_const x).scale ((τ:ℂ)^j))
  refine h.equal (fun z _ => ?_)
  simp only [subMoment,smul_smul,add_smul,smul_add]
  rw [div_mul_eq_mul_div,← mul_div_assoc]

theorem wave_jet_expansion (hτ : 0 < τ) (hj : 1 ≤ j)
    (k n : ℕ) (b : ℕ → ℂ) (x : E) :
    Expansion n (fun z => (τ:ℂ)^(j-1) • (waveMoment k j b z • x)) (waveJet τ k j b x) := by
  have h := ((ordinary_expansion k τ n).product (polynomial_expansion τ j n x)).add
    (((start_expansion k n b).apply_const x).scale ((τ:ℂ)^(j-1)))
  refine h.equal (fun z _ => ?_)
  have ht : (τ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have he : (τ:ℂ)^j = (τ:ℂ)^(j-1) * (τ:ℂ) := by rw [← pow_succ,Nat.sub_add_cancel hj]
  rw [waveMoment,add_smul,smul_add]
  congr 1
  simp only [smul_smul,symbol,he]
  rw [show (τ:ℂ)⁻¹ * bdf k z *
      ((τ:ℂ)^(j-1) * (τ:ℂ) / (j.factorial:ℂ) * moment j z) =
      (τ:ℂ)^(j-1) * (bdf k z * moment j z / (j.factorial:ℂ)) by
    field_simp]

variable [CompleteSpace E]

theorem Admissible.sub_mode (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) (j : ℕ) (b : ℕ → ℂ) (x : E) :
    transfer (discreteResponse M k τ α) (subJet τ k j b x) n =
      discretePulse M k (j+1) α θ τ (n*τ) (subMoment k j b) x :=
  g.mode (by omega) (sub_diff _ _ _) (sub_jet_expansion τ k j n b x) x (fun _ _ => rfl)

theorem Admissible.wave_mode (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) (hj : 1 ≤ j) (b : ℕ → ℂ) (x : E) :
    transfer (discreteResponse M k τ α) (waveJet τ k j b x) n =
      discretePulse M k j α θ τ (n*τ) (waveMoment k j b) x :=
  g.mode hj (wave_diff _ _ _) (wave_jet_expansion g.sector.step hj k n b x) x (fun _ _ => rfl)

theorem Admissible.first_mode (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) {u₀ : ℕ → ℂ} {b : ℕ → ℕ → ℂ}
    (hk : 2 ≤ k) (h₃₀ : atOne k (fun z => mu k u₀ z - 1))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) (x : E) :
    transfer (discreteResponse M k τ α) (waveJet τ k 1 (initialCorrection k b) x) n =
      discretePulse M k 1 α θ τ (n*τ) (correctedConstant k u₀) x := by
  refine g.mode le_rfl (corrected_diff _ _)
    (wave_jet_expansion g.sector.step le_rfl k n _ x) x (fun z hz => ?_)
  rw [first_wave_match hk h₃₀ h₃₂ (g.sector.no_pole (.inl hz))]

#print axioms Admissible.first_mode

end NonLocalLib.Application.H9Continue
