module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileGenerator
public import NonLocalLib.Kernel.ProfileDiagonal
public import NonLocalLib.Kernel.ProfileSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A single asymptotic law for symmetric bounded jump kernels
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {q : Lp ℝ 2 μ} {u : ℝ → Lp ℝ 2 μ} {b : ℝ}

def Decay (b : ℝ) (u : ℝ → Lp ℝ 2 μ) :=
  ∀ t, 0 ≤ t → ‖u t‖ ≤ exp (-b*t)*‖u 0‖

def Asymptotics (d : X → ℝ) (u : ℝ → Lp ℝ 2 μ) (q : Lp ℝ 2 μ) :=
  Tendsto u atTop (𝓝 q) ∧
  ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂μ, |u 0 x| ≤ M) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ᵐ x ∂μ, |u t x| ≤ M+C*t) ∧
    Leading d u q ∧
    Tendsto (fun s => height μ (⇑(u s))/s) atTop (𝓝 (edge μ d (fun x => d x*q x))) ∧
    ∀ δ : ℝ, 0 < δ → (∀ᵐ x ∂μ, δ ≤ d x) →
      UniformLimit u q ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ᵐ x ∂μ, |u t x| ≤ C

theorem Acts.asymptotics (h : Acts k d A) (hd : Loss μ d) (hl : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hu : Orbit A u) (hq : A q = 0) (ht : Tendsto u atTop (𝓝 q))
    {C : ℝ} (hc : 0 ≤ C) (hv : ∀ s, 0 ≤ s → ‖u s‖ ≤ C) :
    Asymptotics d u q := by
  refine ⟨ht,fun M hM h0 => ?_⟩
  let L := SquareOrder.ceiling μ k*C
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) hc
  have hb (s : ℝ) (hs : 0 ≤ s) : ∀ᵐ x ∂μ, |u s x| ≤ M + L*s :=
    (h.broad hu hs le_rfl hl hc hM h0 hv).mono (fun _ hx => hx.1)
  have hm : BoundedAt u := fun s hs => ⟨_,by exact add_nonneg hM (mul_nonneg hL hs),hb s hs⟩
  have hr := h.leading hd hl hu hq ht hm
  refine ⟨⟨L,hL,hb⟩,hr,?_,fun δ hδ h' =>
    ⟨h.uniform hd hδ h' hu hq ht hm,M+L/δ,by positivity,fun s hs => ?_⟩⟩
  · apply hr.height_limit hm hl (EventuallyEq.rfl) (B:=SquareOrder.ceiling μ k*‖q‖)
    refine ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _),?_⟩
    filter_upwards [h.mode hq] with x hx
    rw [hx]
    exact row_estimate k q x
  exact (h.broad hu hs hδ.le h' hc hM h0 hv).mono (fun _ hx => hx.2 δ hδ le_rfl)

theorem Acts.profile (h : Acts k d A) (hs : ∀ x y, k.k x y = k.k y x)
    (hu : Orbit A u) (hr : ∀ t, 0 ≤ t → ⟪u t,A (u t)⟫ ≤ -b*‖u t‖^2)
    (hd : Loss μ (fun x => d x - b)) (hl : ∀ᵐ x ∂μ, b ≤ d x) :
    Decay b u ∧ ∃ q, Projects (shift A b) (u 0) q ∧
      Asymptotics (fun x => d x - b) (normalized b u) q := by
  obtain ⟨q,ht,hq⟩ := projection_limit (h.symm hs) hu hr
  refine ⟨?_,q,hq,(h.shifted b).asymptotics hd (hl.mono fun _ hx => sub_nonneg.mpr hx)
    (boosted hu) hq.1 ht (norm_nonneg (u 0)) (fun _ hs => contraction hu hr hs)⟩
  intro t ht
  have hv := contraction hu hr ht
  rw [normalized,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hv
  rw [neg_mul,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  exact hv

end NonLocalLib.Kernel.ProfileFlow
