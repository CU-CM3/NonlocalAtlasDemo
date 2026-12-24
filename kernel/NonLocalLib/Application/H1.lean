module

public import NonLocalLib.Kernel.StoppedIntegral
import Mathlib.Tactic.Ring

/-!
# H1: the stochastic formula for a generalized solution

arXiv:1810.08788v1 (2018), Definition 3.7 and Theorem 3.10(ii)–(iii),
PDF pp. 11–14. https://arxiv.org/pdf/1810.08788v1
SHA-256 e1a4c07bbae5dcf6ad4547a74ea9870e70bfeac1440af461d26e25c03e7a423d.

Work at one starting point (t,x). Y records the time process and
Brownian position together. T and D are the temporal and spatial exit
times, respectively. For (3.2), set H = 0 and evaluate Φ at the initial
time. For (3.3), H is the history correction and Φ the extended history.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H1
open NonLocalLib.Kernel.StoppedIntegral MeasureTheory Set Filter Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def meet (T D : Ω → ℝ) (ω : Ω) := min (T ω) (D ω)

def terminal (T D : Ω → ℝ) (Y : Ω × ℝ → E) (Φ : E → ℝ) (ω : Ω) :=
  if T ω < D ω then Φ (Y (ω,T ω)) else 0

/-- A carries the conditions imposed on approximating data, including
compatibility at the initial time. -/
structure Approximation (A : (E → ℝ) → Prop) (μ : Measure E)
    (q : E → ℝ) (g : ℕ → E → ℝ) : Prop where
  allowed : ∀ n, A (g n)
  measurable : ∀ n, Measurable (g n)
  bounded : ∃ C : ℝ, ∀ n x, |g n x| ≤ C
  limit : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (q x))

def GeneralizedValue (A : (E → ℝ) → Prop) (μ : Measure E) (q : E → ℝ)
    (solve : (E → ℝ) → ℝ) (u : ℝ) : Prop :=
  ∃ g, Approximation A μ q g ∧ Tendsto (fun n => solve (g n)) atTop (𝓝 u)

variable {P : Measure Ω} {T D : Ω → ℝ}
  {Y : Ω × ℝ → E} {Φ f H Δ : E → ℝ} {μ : Measure E}
  {A : (E → ℝ) → Prop} {solve : (E → ℝ) → ℝ} {v : ℝ}

theorem model (ht : Measurable T) (hd : Measurable D) (hY : Measurable Y)
    (ht0 : ∀ ω, 0 ≤ T ω) (hd0 : ∀ ω, 0 ≤ D ω) (hi : Integrable T P) :
    Model P (meet T D) Y := by
  have hm : Measurable (meet T D) := ht.min hd
  have hn : ∀ ω, 0 ≤ meet T D ω := fun ω => le_min (ht0 ω) (hd0 ω)
  refine ⟨hm, hn, hi.mono' hm.aestronglyMeasurable ?_, hY⟩
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]
    exact min_le_left _ _

omit [MeasurableSpace E] in
/-- Spatial exit first, including a tie, kills the terminal datum. -/
theorem boundary (h : ∀ᵐ ω ∂P, D ω ≤ T ω → Φ (Y (ω,D ω)) = 0) :
    (fun ω => Φ (Y (ω,meet T D ω))) =ᵐ[P] terminal T D Y Φ := by
  filter_upwards [h] with ω hω
  rcases lt_or_ge (T ω) (D ω) with hl | hl
  · simp [meet, terminal, hl, min_eq_left hl.le]
  · simp [meet, terminal, not_lt.mpr hl, min_eq_right hl, hω hl]

variable [IsProbabilityMeasure P]

-- claim: H1-t3-10@1
/-- At a fixed starting point, a generalized limit exists independently
of the approximating sequence and equals the stopped expectation (3.2)
or its history version (3.3). Assumes a measurable joint process with
absolutely continuous survivor laws at almost all positive times, finite
mean temporal lifetime, an available sequence of admissible data, the
generator-solution representation on those data, and the relevant
Dynkin identity with zero spatial exit values. The proof supplies the
occupation-measure and dominated-convergence arguments. It does not
construct Brownian motion or the time process, prove the generator or
Dynkin inputs, or derive the history correction from the jump kernel. -/
theorem stochastic_formula (ht : Measurable T) (hd : Measurable D) (hY : Measurable Y)
    (ht0 : ∀ ω, 0 ≤ T ω) (hd0 : ∀ ω, 0 ≤ D ω) (hi : Integrable T P)
    (hs : ∀ᵐ s ∂volume.restrict (Ioi 0), survivors P (meet T D) Y s ≪ μ)
    (hbd : ∀ᵐ ω ∂P, D ω ≤ T ω → Φ (Y (ω,D ω)) = 0)
    (hf : Integrable f (occupation P (meet T D) Y))
    (hh : Integrable H (occupation P (meet T D) Y))
    (hΔ : Integrable Δ (occupation P (meet T D) Y))
    (hΦ : Integrable (fun ω => Φ (Y (ω,meet T D ω))) P)
    (hdyn : (∫ ω, Φ (Y (ω,meet T D ω)) ∂P) =
      v + source P (meet T D) Y (fun x => H x + Δ x))
    (hsol : ∀ q, A q → solve q =
      v + source P (meet T D) Y Δ + source P (meet T D) Y q)
    (hseq : ∃ g, Approximation A μ (fun x => f x + H x) g) (u : ℝ) :
    Integrable (terminal T D Y Φ) P ∧ (GeneralizedValue A μ (fun x => f x + H x) solve u ↔
      u = (∫ ω, terminal T D Y Φ ω ∂P) +
        ∫ ω, ∫ s in Ioo 0 (meet T D ω), f (Y (ω,s)) ∂volume ∂P) := by
  refine ⟨hΦ.congr (boundary hbd), ?_⟩
  have a := model ht hd hY ht0 hd0 hi
  have key (g) (hg : Approximation A μ (fun x => f x + H x) g) :
      Tendsto (fun n => solve (g n)) atTop
        (𝓝 ((∫ ω, terminal T D Y Φ ω ∂P) + source P (meet T D) Y f)) := by
    obtain ⟨C, hb⟩ := hg.bounded
    have h := a.convergence hs hg.measurable hb
      (show Integrable (fun x => f x + H x) _ from hf.add hh) hg.limit
    rw [a.add hf hh] at h
    have hc : Tendsto (fun _ : ℕ => v + source P (meet T D) Y Δ) atTop
        (𝓝 (v + source P (meet T D) Y Δ)) := tendsto_const_nhds
    have he : (∫ ω, terminal T D Y Φ ω ∂P) + source P (meet T D) Y f =
        v + source P (meet T D) Y Δ +
          (source P (meet T D) Y f + source P (meet T D) Y H) := by
      rw [← integral_congr_ae (boundary hbd), hdyn, a.add hh hΔ]
      ring
    simp_rw [fun n => hsol (g n) (hg.allowed n), he]
    exact hc.add h
  constructor
  · rintro ⟨g, hg, hlim⟩
    exact tendsto_nhds_unique hlim (key g hg)
  · intro he
    obtain ⟨g, hg⟩ := hseq
    exact ⟨g, hg, he.symm ▸ key g hg⟩

#print axioms stochastic_formula

end NonLocalLib.Application.H1
