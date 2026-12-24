module

public import NonLocalLib.Application.E6EulerContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Generation of the continuous contraction semigroup

Splitting one uniform grid at the rounded first endpoint, then passing
the two pieces to their limits, proves the semigroup law. Both the
elliptic resolver and the bounded flow are constructed for the actual
fractional jump measure. No evolution existence assumption is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerFlow
open MeasureTheory Real Filter Set Topology E6Mild E6MildTests
open E6EulerGrid E6EulerConvergence E6EulerContinuity NonLocalLib.Kernel ContractiveExtension
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m : ℝ} {J : Resolver μ} {U : ℝ≥0 → bounded μ → bounded μ}

theorem cut {s t : ℝ≥0} {h : ℝ} {i : ℕ} (hh : 0 < h)
    (hi : i*h = (s:ℝ)+(t:ℝ)) :
    ∃ j k : ℕ, j+k = i ∧ (t:ℝ)-h ≤ j*h ∧ j*h ≤ (t:ℝ) := by
  let j := ⌊(t:ℝ)/h⌋₊
  have h₁ : (j:ℝ)*h ≤ (t:ℝ) := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  have h₂ : (t:ℝ) < (j+1:ℝ)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have h₃ : j ≤ i := by
    have h₄ : (j:ℝ) ≤ i := le_of_mul_le_mul_right (h₁.trans
      (hi.symm ▸ le_add_of_nonneg_left s.coe_nonneg)) hh
    exact_mod_cast h₄
  refine ⟨j,i-j,Nat.add_sub_of_le h₃,?_,h₁⟩
  rw [add_mul,one_mul] at h₂
  linarith only [h₂]

theorem split {s t : ℝ≥0} (hst : 0 < s+t) :
    ∃ j k : ℕ → ℕ, (∀ n, j n+k n = n+1) ∧
      Mesh t (width (s+t)) j ∧ Mesh s (width (s+t)) k := by
  let a := width (s+t)
  have ha (n : ℕ) : ((n+1:ℕ):ℝ)*a n = (s:ℝ)+(t:ℝ) := exact_time _ _
  choose j k he hl hu using fun n => cut (s := s) (t := t) (width_pos hst n) (ha n)
  have hj : Tendsto (fun n => (j n:ℝ)*a n) atTop (𝓝 (t:ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds hl hu
    simpa only [sub_zero] using (width_zero (s+t)).const_sub (t:ℝ)
  refine ⟨j,k,he,⟨width_pos hst,width_zero _,hj⟩,⟨width_pos hst,width_zero _,?_⟩⟩
  have hk := hj.const_sub ((s:ℝ)+(t:ℝ))
  rw [add_sub_cancel_right] at hk
  apply hk.congr'
  exact Eventually.of_forall fun n => by
    change (s:ℝ)+(t:ℝ) - j n*a n = k n*a n
    rw [← ha n,← he n,Nat.cast_add,add_mul,add_sub_cancel_left]

theorem compose (hU : Limit J U) (hm : 0 < m) (hJ : Stationary μ κ m J)
    (hd : Approx J) (s t : ℝ≥0) (f : bounded μ) : U (s+t) f = U s (U t f) := by
  rcases (show 0 ≤ s from bot_le).eq_or_lt with h|h
  · subst s
    rw [zero_add,hU.start]
  have hst := add_pos_of_pos_of_nonneg h (show 0 ≤ t from bot_le)
  obtain ⟨j,k,he,hj,hk⟩ := split hst
  let a := width (s+t)
  apply Subtype.ext
  apply tendsto_nhds_unique (hU.endpt _ hst f)
  apply near (hU.mesh hm hJ hd hk (U t f))
  have hr := tendsto_iff_dist_tendsto_zero.mp (hU.mesh hm hJ hd hj f)
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hr
  intro n
  change dist ((J (a n))^[n+1] f).val ((J (a n))^[k n] (U t f)).val ≤
    dist ((J (a n))^[j n] f).val (U t f).val
  rw [← he n,add_comm (j n),Function.iterate_add_apply]
  exact close hm hJ (width_pos hst n) _ _ _

theorem generate (hm : 0 < m) (hJ : Stationary μ κ m J) (hd : Approx J) :
    ∃ T, BoundedFlow κ m J T := by
  obtain ⟨U,hU⟩ := produce hm hJ hd
  let T : Flow (bounded μ) :=
    ⟨bounded_dense μ,U,hU.start,compose hU hm hJ hd,hU.positive hm hJ⟩
  exact ⟨T,hJ,hU.time hm hJ hd,fun f t ht => hU.endpt t ht f⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {σ c : ℝ}

theorem fractional (ν : Measure E) [ν.IsAddHaarMeasure]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m) :
    ∃ J : Resolver ν, ∃ T, BoundedFlow (jumps ν σ c) m J T := by
  obtain ⟨J,hJ⟩ := E5TraceResolvent.jump_solver ν σ c hm
  exact ⟨J,generate hm hJ (fun f _ hε => E6EulerDense.near hσ hc hm hJ f hε)⟩

#print axioms generate
#print axioms fractional

end NonLocalLib.Application.E6EulerFlow
