module

public import NonLocalLib.Application.H3JointFault
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H3 · Controlling pairs of jumps under renewal sampling

The high-probability clock set has a terminal count at most M and
short increments. For each fixed waiting path there, sum the two-exit
bounds over its consecutive blocks. Integrate the common bound only
after this sum, to avoid multiplying the error by the number of cells.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod
open IndependentLimits Clock Payoff
open InverseClock Renewal

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

variable {K : ℝ → E →L[ℝ] E} [SecondCountableTopology (E →L[ℝ] E)]

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ} {c β : ℝ}

variable {M : ℝ}

omit [SecondCountableTopology (E →L[ℝ] E)] in
theorem Sample.random_cells (p : Sample P Y) (hm : ∀ i, Measurable (J i))
    (hc : 0 < c) (hr : 0 < q c) (hh : 0 < h) (ha : 0 < a) (hv : 0 < η)
    (hM : 0 < M) (hs : Control P Y (B (q c)) (q c) a (η/M) δ)
    (hd : R.real ((Skorokhod.sample h n ∘ counts q J c) ⁻¹' excess M δ n) < η) :
    (P.prod R).real {v | ¬ Cells (trials B Y q J c v) (2*a) h n} ≤ η + η := by
  let D := (Skorokhod.sample h n ∘ counts q J c) ⁻¹' excess M δ n
  let F := jointFault Y (B (q c)) J c a h n
  have hD : MeasurableSet D := count_sample hm h c q n (closed_excess _ _ _).measurableSet
  have hF : MeasurableSet F := p.joint_measurable hm _ _ _ _ _
  have hS : {v | ¬ Cells (trials B Y q J c v) (2*a) h n} ⊆ F :=
    fun v he => failures (Y := Y) (F := B (q c)) (n := n) (scheduled J hc v.2) ha hh he
  refine (ProductBound.sections hD hF hS hv.le ?_).trans (add_le_add hd.le le_rfl)
  intro g hg
  let z := Skorokhod.sample h n (counts q J c g)
  have hz : z ∉ excess M δ n := hg
  have hp := scheduled J hc g
  have hl (i : ℕ) (hi : i < n) : (cost (indices J c g) h i:ℝ) / q c ≤ δ := by
    rw [cost_eq hp hh]
    exact (safe_increment hz ⟨i,hi⟩).le
  exact (hs.budget hp hr hh (div_pos hv hM).le hl).trans
    ((mul_le_mul_of_nonneg_left (safe_endpoint hz).le (div_pos hv hM).le).trans_eq
      (div_mul_cancel₀ _ hM.ne'))

theorem random_resolved (p : Attraction P Q Y B K A) (hi : Free Q A)
    (w : Attracted R L J b U) (d : Law L U β) (hf : Free L U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1))
    (hu : Tendsto u atTop atTop) :
    Resolved (P.prod R) (fun j => trials B Y q J (u j)) atTop := by
  intro T hT ε he η hη
  have hv := (scale_infinite hk).comp hu
  have ha : ∀ᵐ v ∂L, Continuous (passage U v) :=
    d.valid.mono fun _ h => h.inverse_continuous
  obtain ⟨M,hM,hcut⟩ := clock_cutoff (clock_observations w d hf hk) hT he ha (half_pos hη)
  obtain ⟨δ,hδ,hw⟩ := p.toSample.control (p.marginals (hi Unit)) p.paths p.eval hv
    (half_pos he) (div_pos (half_pos hη) hM)
  obtain ⟨h,⟨hh,hh'⟩,n,hn,hd⟩ := hcut δ hδ
  refine ⟨h,⟨hh,hh'⟩,n,hn.ge,?_⟩
  filter_upwards [hw,hu.eventually hd,hu.eventually (eventually_gt_atTop 0),
    hv.eventually (eventually_gt_atTop 0)] with j h₁ h₂ h₃ h₄
  have hb := p.toSample.random_cells w.measure h₃ h₄ hh (half_pos he) (half_pos hη) hM
    (q := q) (B := B) h₁ h₂
  rwa [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),add_halves] at hb

#print axioms random_resolved

end NonLocalLib.Application.H3.Jump
