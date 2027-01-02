module

public import NonLocalLib.Application.P4Dual

/-!
# P4 — square-integrable data are admissible

Concrete L² loads give integrable pairings and finite energy-dual norms.
For the free problem this is a bound on the gauge section. Balance is
still needed for equilibrium on the entire space.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

open Kernel.DualWork

variable {I Ω : Set V} {b g : V → V}

theorem square_input (ho : Ω ⊆ s) (hb : MemLp b 2 (dom Ω)) (v : Fields s) :
    testable Ω b v ∧ |loadOn Ω b v| ≤ ‖hb.toLp b‖ * ‖v‖ := by
  have hv := (Lp.memLp v).mono_measure (Measure.restrict_mono_set _ ho)
  have eq : (fun x => ⟪hb.toLp b x,hv.toLp v x⟫) =ᵐ[dom Ω] (fun x => ⟪b x,v x⟫) := by
    filter_upwards [MemLp.coeFn_toLp hb,MemLp.coeFn_toLp hv] with x hx hy
    rw [hx,hy]
  refine ⟨(L2.integrable_inner (𝕜:=ℝ) _ _).congr eq,?_⟩
  rw [loadOn,← integral_congr_ae eq,← L2.inner_def]
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Lp.norm_toLp,Lp.norm_def v]
  exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ ho))

theorem ratios_bounded {W : Submodule ℝ (Fields s)} {F : Fields s → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ v, |F v| ≤ C * ‖v‖)
    (hc : ∃ c > 0, ∀ v ∈ W, c * ‖v‖ ≤ norm18 s w κ η v) :
    BddAbove (ratios W (size18 w κ η) F) := by
  obtain ⟨c,hc,low⟩ := hc
  have h := div_nonneg hC hc.le
  refine ⟨C / c,Kernel.DualWork.upper h (fun v hv => (hF v).trans ?_)⟩
  calc
    _ = C / c * (c * ‖v‖) := by rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (low v hv) h

theorem square_body (H : Coefficients s w κ η) (hs : IsConnected s)
    (hi : I ⊆ s) (ho : (interior I).Nonempty) (hb : MemLp b 2 (dom (s \ I))) :
    (∀ v : Fields s, fixedOn I v → testable (s \ I) b v) ∧
    BddAbove (ratios (fixedSpace hi) (size18 w κ η) (loadOn (s \ I) b)) :=
  ⟨fun v _ => (square_input sdiff_subset hb v).1,
    ratios_bounded (norm_nonneg _) (fun v => (square_input sdiff_subset hb v).2)
      (fixed_lower H hs hi ho)⟩

theorem square_traction (H : Coefficients s w κ η) (hs : IsConnected s)
    (hi : I ⊆ s) (hb : MemLp b 2 (dom (s \ I))) (hg : MemLp g 2 (dom I)) :
    FreeData s I b g ∧
    BddAbove (ratios (balanced H.rows.bounded) (size18 w κ η) (freeLoad I b g)) := by
  have h₁ := square_input (s:=s) sdiff_subset hb
  have h₂ := square_input hi hg
  refine ⟨⟨hi,fun v => (h₁ v).1,fun v => (h₂ v).1⟩,
    ratios_bounded (add_nonneg (norm_nonneg (hb.toLp b)) (norm_nonneg (hg.toLp g)))
      ?_ (balanced_lower H hs)⟩
  intro v
  simp only [add_mul,freeLoad]
  exact (abs_add_le _ _).trans (add_le_add (h₁ v).2 (h₂ v).2)

#print axioms square_input
#print axioms square_body
#print axioms square_traction

end NonLocalLib.Application.P4.Body
