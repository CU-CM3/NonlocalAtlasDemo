module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierStep
public import NonLocalLib.Application.G8PowerBarrierCosts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a quantitative estimate across any fixed number of bandwidths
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

open Barrier

variable {N : ℕ} {c m : ℝ}

def innerCost (N : ℕ) (m c p α : ℝ) :=
  (4*(N:ℝ)) * constant m c (floor p α N)

def residual (n : ℕ) (h α : ℝ) := Real.sqrt n*h^((1:ℝ)+α/2)

theorem inside (H : Local L i γ f R p α b F D) (hη : Voids.Profile η) (hN : 1 ≤ (N:ℝ))
    (hh : 0 < h) (hr : 2*N*h ≤ R) (hz : ENNReal.ofReal (1+h^(-α)) ≤ ζ)
    (hn : 0 < n) (hc : 0 < c) (hd : Dense z n (L i) h N c)
    (hm : 0 ≤ m) (he : graph z L n d η h (capped L γ ζ) u ≤ ENNReal.ofReal m)
    (hg : u (L i) = g i) (k : Fin n ⊕ ι) (hk : dist (node z L n k) (L i) ≤ N*h) :
    |u (node z L n k)-g i| ≤ innerCost N m c p α * residual n h α := by
  let C := constant m c (floor p α N)
  let T := C*Real.sqrt n*h^((1:ℝ)+α/2)
  have aux (j : ℕ) (hj : (j:ℝ) ≤ 4*N) : ∀ k : Fin n ⊕ ι,
      dist (node z L n k) (L i) ≤ j*(h/4) → |u (node z L n k)-g i| ≤ j*T := by
    induction j with
    | zero =>
      intro k hk'
      simp only [Nat.cast_zero,zero_mul,dist_le_zero] at hk'
      simp [hk',hg]
    | succ j ih =>
      intro k hk'
      push_cast at hj hk' ⊢
      have ht : j*(h/4)+h/4 ≤ N*h := by linarith only [mul_le_mul_of_nonneg_right hj hh.le]
      have hj' : (j:ℝ) ≤ 4*N := by linarith
      have hk₀ : dist (node z L n k) (L i) ≤ N*h := by linarith
      obtain ⟨l,hl,S,hs,hs',hc'⟩ := step hn hc hh (by positivity : 0 ≤ j*(h/4))
        hd hk₀ (by linarith)
      have h1 : |u (node z L n k)-u (node z L n l)| ≤ T :=
        difference H hη hN hh hr hz hn hc hm he k l hk₀ (by linarith) hs hs' hc'
      exact (abs_sub_le _ (u (node z L n l)) _).trans
        (by linarith only [h1,ih hj' l hl])
  have ha := aux (4*N) (by push_cast; exact le_rfl) k (by push_cast; linarith)
  push_cast at ha
  convert ha using 1
  unfold innerCost residual T C
  ring

end NonLocalLib.Application.G8.PowerBarrier
