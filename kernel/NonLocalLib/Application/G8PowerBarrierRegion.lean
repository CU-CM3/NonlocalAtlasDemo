module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierSampling
public import NonLocalLib.Application.G8PowerBarrierMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · the fixed scales for the inner chain and outer comparison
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

variable [Fintype ι]

def Strict (z : ℕ → Vec d) (L : ι → Vec d) (i : ι) (n : ℕ) (η : ℝ → ℝ)
    (h : ℝ) (γ : Vec d → ℝ) (α β δ : ℝ) (N : ℕ) :=
  ∀ ζ, ENNReal.ofReal (1+h^(-α)) ≤ ζ → ∀ k, N*h < dist (node z L n k) (L i) →
    dist (node z L n k) (L i) < δ →
    node z L n k ∉ range L ∧ row z L n η h (capped L γ ζ) (radial (L i) β) (node z L n k) < 0

theorem region (H : Local L i γ f R p α b F D)
    (hη : Radial η B) (hη' : Voids.Profile η) (j : Fin d)
    (hβ : 0 < β) (he : β < α+2-d) :
    ∃ δ > 0, ∃ N : ℕ, 1 ≤ (N:ℝ) ∧
      ∀ h : ℝ, ∀ hh : 0 < h, ∀ P : Debias.Patch f (ball (L i) (R/2)) b h,
      ∀ n : ℕ, 0 < n → ∀ z : ℕ → Vec d,
        Accurate z n P hh hη j → Strict z L i n η h γ α β δ N := by
  obtain ⟨δ,hd,hd',hr,_,hstrict⟩ := negative H hη j (nondegenerate hη hη' j)
    hβ he (Debias.size (profile hη j).mass B b)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (max (2*p) (1/δ)))
  obtain ⟨ha,hb,hc⟩ := (show 1 < (N:ℝ) ∧ 2*p < N ∧ 1/δ < N by simpa [max_lt_iff] using hN)
  refine ⟨δ,hd,N,ha.le,?_⟩
  intro h hh P n hn z hz ζ hζ k hk hk'
  let x := node z L n k
  let r := dist x (L i)
  have h0 : 0 < r := lt_trans (by positivity : 0 < (N:ℝ)*h) hk
  have hs : h/r ≤ δ := by
    have ho : (1/δ)*h < r := (mul_lt_mul_of_pos_right hc hh).trans hk
    rw [one_div,← div_eq_inv_mul,div_lt_iff₀ hd] at ho
    exact (div_le_iff₀ h0).mpr (by linarith)
  have hw : Shell (L i) x r h p R :=
    ⟨rfl,h0,hk'.le.trans hr,hs.trans hd',((mul_lt_mul_of_pos_right hb hh).trans hk).le⟩
  have hf : x ∉ range L := (separated H hw (y := x) (by rw [dist_self]; positivity)).1.2
  refine ⟨hf,annulus H hw hh hη hζ hn ?_⟩
  have hx : x ∈ ball (L i) (R/2) := mem_ball.mpr (by
    change r < R/2
    linarith only [show r < δ from hk',hr,hd])
  dsimp only [r,x] at *
  cases k with
  | inr l => exact (hf ⟨l,rfl⟩).elim
  | inl l =>
    exact hstrict h hh P n (draws z n) l _ rfl h0 hk'.le hs (hz l hx)

end NonLocalLib.Application.G8.PowerBarrier
