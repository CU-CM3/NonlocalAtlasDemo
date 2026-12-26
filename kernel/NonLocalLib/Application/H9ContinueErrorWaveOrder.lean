module

public import NonLocalLib.Application.H9ContinueErrorSubOrder
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · Wave estimates with an arbitrary fixed strict CFL margin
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

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

variable {u₀ c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

def waveOrder (M : Submodule ℂ (E × E)) (k : ℕ) (α θ : ℝ) (u₀ c : ℕ → ℂ)
    (b : ℕ → ℕ → ℂ) (allowed : ℝ → Prop) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → allowed τ → ∀ n : ℕ, 0 < n →
    ∀ Y : ℕ → ℝ → E, TimeDerivatives Y k (n*τ) → Y 0 0 = 0 →
    IntegrableOn (weighted (n*τ) (α-2) (Y k)) (Ioo 0 (n*τ)) →
    ∀ v Av u Au : E, graph M v Av → graph M u Au →
    ∀ U AU : ℕ → E, (∀ j ≤ n, graph M (U j) (AU j)) → U 0 = v → AU 0 = Av →
    (∀ j, 0 < j → j ≤ n →
      WaveStep k τ α (k-2) v Av u Au (init Y) (samples (Y 0) τ) U AU u₀ c b j) →
    ‖U n - mild M (k-1) α θ v Av u Au (differentiate Y) (n*τ)‖ ≤ C*τ^k *
      ((n*τ)^(α-k)*‖Av+Y 1 0‖ + (n*τ)^(α+1-k)*‖Au‖ +
        derivativeNorm k (k-2) α (n*τ) (differentiate Y) +
        weightedNorm (n*τ) (α-2) (Y k))

theorem waveOrder.mono {allowed allowed' : ℝ → Prop}
    (h : waveOrder M k α θ u₀ c b allowed) (ha : ∀ τ : ℝ, allowed' τ → allowed τ) :
    waveOrder M k α θ u₀ c b allowed' := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun τ hτ hs => h τ hτ (ha τ hs)⟩

variable [CompleteSpace E]

theorem wave_uniform (h : Stable k α cfl β θ) (hm : sectorial M)
    (ha : 0 ≤ a) (hb : a < β) (hk : 2 ≤ k) (hα : α < 2)
    (h₃₀ : atOne k (fun z => mu k u₀ z - 1)) (h₃₁ : criterion k 2 (velocityMoment k c))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) :
    waveOrder M k α θ u₀ c b (smallStep M α cfl a) := by
  obtain ⟨_,he,hv,hd⟩ := appendixE h hk hm ha hb h₃₀ h₃₁ h₃₂
  have hc := (integrated_mode h hm ha hb (constant_continuous _ _) he).uniform
  have hl := (integrated_mode h hm ha hb (velocityMoment_continuous _ _) hv).uniform
  have ht := (lagBound.source h hm hk
    (lag_bound_wave h hm ha hb hk hα)).uniform
  have hj : ∀ᶠ C : ℝ in atTop, ∀ i ∈ range (k-3),
      modeRate M k (i+2) α θ cfl a (waveMoment k (i+2) (b (i+2))) C := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hi' := mem_range.mp hi
    exact (integrated_mode h hm ha hb (wave_diff _ _ _).continuousOn
      (hd (i+2) (by omega) (by omega))).uniform
  obtain ⟨C,hC,hc,hl,hj,ht⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (hc.and (hl.and (hj.and ht)))).exists
  refine ⟨C,hC,fun τ hτ hs n hn Y hY hY₀ hw v Av u Au hv hu U AU hU h₀ ha₀ step => ?_⟩
  have hg := on_grid hτ hn
  have g := h.admissible hm hb hs (h.grid hτ hg)
  have hD := hY.last h.order (hτ.trans_le hg) (sub_nonpos.mpr hα.le) hw
  have hi : U n - v - ((n*τ:ℝ):ℂ) • u = waveIncrement τ v u U n := by
    rw [waveIncrement,ofReal_mul,ofReal_natCast,smul_smul,mul_comm]
  rw [← sub_sub_sub_cancel_right (U n) _ v,
    ← sub_sub_sub_cancel_right (U n-v) _ (((n*τ:ℝ):ℂ) • u),hi,
    g.wave_solve hk hY hD hY₀ h₃₀ h₃₂ hv hu hU h₀ ha₀ step,mild_wave M hk,
    norm_terminal_wave hk,← add_assoc _ (derivativeNorm _ _ _ _ _) _,
    add_assoc _ (_ * ‖waveTerminal Y k‖) (weightedNorm _ _ _)]
  have h₁ := hc.initial hτ hg hs (Av+Y 1 0)
  have h₂ := hl.velocity hτ hg hs Au
  have h₃ := modeRate.derivatives (A := fun i => waveMoment k (i+2) (b (i+2)))
    hj hτ hg hs (fun i => init Y (i+1))
  have h₄ := ht τ hτ hs n hn (waveTerminal Y k) (Y k) hD hw
  exact error_add (error_add (error_add h₁ h₂) h₃) h₄

#print axioms wave_uniform

end NonLocalLib.Application.H9Continue
