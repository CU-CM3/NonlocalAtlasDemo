module

public import NonLocalLib.Application.E8BoundaryUniform
public import NonLocalLib.Application.E8BoundaryExit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive lower bound valid for every extension of the error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

theorem error_bound [NeZero n] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hv : Outside Ω v) (hs : 1/2 < s) (ht : Test Ω u) (hf : Whole s f)
    (he : f =ᵐ[volume.restrict Ω] (fun x => 1-u x)) :
    volume.real Ω ≤ gridConst s v * energy s f := by
  obtain ⟨k,hk⟩ := sample_ae ho hv ht he
  obtain ⟨hm,hv'⟩ := mark_int ho.measurableSet hb.measure_lt_top.ne
  have hi := (grid_integral hs hf v k).1
  refine le_trans ?_ (uniform_estimate hs hf v k)
  rw [← integral_const_mul,← hv']
  apply integral_mono_ae hm (hi.const_mul _)
  filter_upwards [hk] with x hx
  by_cases hx' : x ∈ Ω
  · obtain ⟨i,h₁,h₂⟩ := hx hx'
    have hh := point_bound (decay_pos s) v f x h₁
    rw [h₂,one_pow] at hh
    rw [mark,indicator_of_mem hx']
    exact hh
  rw [mark,indicator_of_notMem hx']
  exact mul_nonneg (mass_pos (decay_pos s) k).le (gridEnergy_nn (decay_pos s) v f k x)

theorem not_approx [NeZero n] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : Ω.Nonempty) (hs : 1/2 < s) : ¬ Approximable s Ω (fun _ => 1) := by
  obtain ⟨v,hv⟩ := outside_exists hb
  have h := gridConst_pos hs v
  intro ha
  obtain ⟨u,f,ht,hf,he,hε⟩ := ha _ (div_pos (vol_pos ho hb hn) h)
  have h' := (lt_div_iff₀ h).mp hε
  rw [mul_comm] at h'
  exact (error_bound ho hb hv hs ht hf he).not_gt h'

theorem strict_inclusion [NeZero n] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : Ω.Nonempty) (hs : 1/2 < s) (hl : s < 1) : Hzero s Ω ⊂ H s Ω := by
  refine ⟨fun _ hx => hx.1,?_⟩
  intro he
  exact not_approx ho hb hn hs (he (constant_domain (by linarith) hl ho hb hn)).2

#print axioms strict_inclusion

end NonLocalLib.Application.E8.Boundary
