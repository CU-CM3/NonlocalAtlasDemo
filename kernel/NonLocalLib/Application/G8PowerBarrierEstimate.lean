module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierControl
public import NonLocalLib.Application.G8PowerBarrierEvent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · the Hölder window through the whole bandwidth interval
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure (Debias.law f)] {Z : ℕ → X → Vec d}

variable [Fintype ι] [NeZero d] {M A U : ℝ} {Ω : Set (Vec d)}

theorem estimate (S : Sample P (Debias.law f) Z) (hf : Measurable f)
    (hU : 0 < U) (hu : ∀ᵐ y ∂volume, f y ≤ U)
    (ho : IsOpen Ω) (hl : ∀ j, L j ∈ Ω) (hi : Function.Injective L)
    (hγ : ContinuousOn γ (Ω \ range L)) (H : Local L i γ f R p α b F D)
    (hη : Radial η B) (hη' : Voids.Profile η) (hβ : 0 < β) (he : β < α+2-d)
    (g : ι → ℝ) (hM : 0 ≤ M) :
    ∃ c > 0, ∃ J > 0, ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ n : ℕ, 1 ≤ n*h^d →
      P.real {ω | ¬ Control (fun l => Z l ω) L g i n η h γ α β M C} ≤
        J*n*Real.exp (-(c*n*h^(d+2))) := by
  have hglob : ∀ᵐ y ∂volume, ENNReal.ofReal (f y) ≤ ENNReal.ofReal U :=
    hu.mono fun _ hy => ENNReal.ofReal_le_ofReal hy
  obtain ⟨A,hA,hG⟩ := density_growth (μ := Debias.law f) rfl hU hglob
  rw [finrank_euclideanSpace_fin] at hG
  let j : Fin d := 0
  obtain ⟨δ,hδ,N,hN,hS⟩ := region H hη hη' j hβ he
  obtain ⟨s,hs,m,hm,hE⟩ := Barrier.bounded ho hl hi hγ hη' g A d
  obtain ⟨t,ht⟩ := grid d N
  let a := min s (min (R/8) (R/(2*N)))
  have hn₀ : 0 < (N:ℝ) := by linarith
  have ha : 0 < a := by
    have h := H.radius
    unfold a
    positivity
  let C := max (outer M δ β) (max (innerCost N m (count d b) p α) (2*M/a^((1:ℝ)+α/2)))
  have hC : outer M δ β ≤ C := le_max_left _ _
  have hC' : innerCost N m (count d b) p α ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC'' : 2*M/a^((1:ℝ)+α/2) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc := count_pos d H.pos
  refine ⟨min 1 (count d b),lt_min zero_lt_one hc,coefficient d t.card,
    by unfold coefficient; positivity,C,lt_of_lt_of_le (by unfold outer; positivity) hC,?_⟩
  intro h hh hh' n hn'
  have hn : 0 < n := by
    by_contra! hh₀
    obtain rfl := Nat.eq_zero_of_le_zero hh₀
    norm_num at hn'
  by_cases hr : h ≤ a
  · obtain ⟨hr₁,hr₂,hr₃⟩ := (show h ≤ s ∧ h ≤ R/8 ∧ h ≤ R/(2*N) by
      simpa [a,le_min_iff] using hr)
    have hr₄ : 2*N*h ≤ R := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hr₃
    have hP := patch H hf hr₂
    apply le_trans _ (compress (by positivity : 0 ≤ (t.card:ℝ)) hc hh hh' hn d)
    apply exceptional S H hA hG hη j hN ht hh hh' hr₄ hn hn' hP
      (fun z => Control z L g i n η h γ α β M C)
    intro z hz hd hacc
    exact small H hη hη' hβ hh hn hN hr₄ hδ hM hm hc
      (fun ζ => hE h hh hr₁ ζ n hn z hz) hd (hS h hh hP n hn z hacc) hC hC'
  · have hv : ∀ ω, Control (fun l => Z l ω) L g i n η h γ α β M C :=
      fun _ => large H.exponent ha (le_of_not_ge hr) hn hM hC'' β
    have hz : {ω | ¬ Control (fun l => Z l ω) L g i n η h γ α β M C} = ∅ :=
      eq_empty_of_forall_notMem fun ω hw => hw (hv ω)
    rw [hz,measureReal_empty]
    unfold coefficient
    positivity

end NonLocalLib.Application.G8.PowerBarrier
