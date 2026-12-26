module

public import NonLocalLib.Application.H9ContinueWeakDiscrete
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The corrected subdiffusion estimate for weak derivatives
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

variable [CompleteSpace E] {u₀ : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

-- claim: H9-t2-4@1
/-- Theorem 2.4 with weak time derivatives for the inverse Laplace solution (11). In the
derivative sum i=0,...,k−2 indexes ℓ=i+1. The constant is chosen
before the final time, the mesh and the forcing. -/
theorem weak_corrected_subdiffusion
    (hk : 2 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 1)
    (hm : sectorial M) (h₁₆ : atOne k (fun z => mu k u₀ z - 1))
    (h₁₇ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k (j+1) (subMoment k j (b j))) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), ∃ C : ℝ, 0 < C ∧
    ∀ T τ : ℝ, 0 < τ → ∀ n : ℕ, 0 < n → n*τ ≤ T →
    ∀ Y : ℕ → ℝ → E, WeakTimeDerivatives Y k T →
    IntegrableOn (weighted (n*τ) (α-1) (Y k)) (Ioo 0 (n*τ)) →
    ∀ v Av : E, graph M v Av →
    ∀ U AU : ℕ → E, (∀ j ≤ n, graph M (U j) (AU j)) → U 0 = v → AU 0 = Av →
    (∀ j, 0 < j → j ≤ n →
      SubStep k τ α (k-2) v Av (init Y) (samples (Y 0) τ) U AU u₀ b j) →
    ‖U n - mild M k α θ v Av 0 0 Y (n*τ)‖ ≤ C*τ^k *
      ((n*τ)^(α-k)*‖Av+Y 0 0‖ +
        (∑ i ∈ range (k-1), (n*τ)^(α+(i:ℝ)+1-k)*‖Y (i+1) 0‖) +
        ∫ s in Ioo 0 (n*τ), (n*τ-s)^(α-1)*‖Y k s‖) := by
  have ho : 1 ≤ k := by omega
  filter_upwards [stable_sub ho hk' ha ha',lemmaC1 ho hk' ha ha' hm h₁₆ h₁₇] with θ h he
  have hc := (integrated_mode h hm le_rfl zero_lt_one (constant_continuous _ _) he.1).uniform
  have ht := (lagBound.source h hm hk
    (lag_bound_sub h hm le_rfl zero_lt_one ha')).uniform
  have hd : ∀ᶠ C : ℝ in atTop, ∀ i ∈ range (k-2),
      modeRate M k (i+2) α θ False 0 (subMoment k (i+1) (b (i+1))) C := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hi' := mem_range.mp hi
    exact (integrated_mode h hm le_rfl zero_lt_one (sub_diff _ _ _).continuousOn
      (he.2 (i+1) (by omega) (by omega))).uniform
  obtain ⟨C,hC,hc,hd,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and (hc.and (hd.and ht))).exists
  refine ⟨C,hC,fun _ τ hτ n hn ht' Y hY' hw v Av hv U AU hU h₀ ha₀ step => ?_⟩
  have hY := hY'.restrict ht'
  have hs : smallStep M α False 0 τ := False.elim
  have hg := on_grid hτ hn
  have g := h.admissible hm zero_lt_one hs (h.grid hτ hg)
  have hD := hY.last (hτ.trans_le hg) (sub_nonpos.mpr ha'.le) hw
  change ‖U n - mild M k α θ v Av 0 0 Y (n*τ)‖ ≤ C*τ^k *
    ((n*τ)^(α-k)*‖Av+Y 0 0‖ + derivativeNorm k (k-1) α (n*τ) Y +
      weightedNorm (n*τ) (α-1) (Y k))
  rw [← sub_sub_sub_cancel_right (U n) _ v,g.weak_sub_solve hk hY hD hv hU h₀ ha₀ step,
    mild_sub M hk,norm_terminal_sub hk,← add_assoc _ (derivativeNorm _ _ _ _ _) _,
    add_assoc _ (_ * ‖terminal Y k‖) (weightedNorm _ _ _)]
  have h₁ := hc.initial hτ hg hs (Av+Y 0 0)
  have h₂ := modeRate.derivatives (A := fun i => subMoment k (i+1) (b (i+1)))
    hd hτ hg hs (init Y)
  have h₃ := ht τ hτ hs n hn (terminal Y k) (Y k) hD hw
  exact error_add (error_add h₁ h₂) h₃

#print axioms weak_corrected_subdiffusion

end NonLocalLib.Application.H9Continue
