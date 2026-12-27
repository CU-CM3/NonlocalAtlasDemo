module

public import NonLocalLib.Application.E8BoundaryOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combine shrinking boundary corrections without losing the endpoint order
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

theorem pair_fades {g : ℕ → X → ℝ} (hg : Fades volume g) (s : ℝ) :
    Fades (pairs n) (fun k => jump s (g k)) := by
  have h₁ : ∀ᵐ z ∂pairs n, ∀ᶠ k in atTop, g k z.1 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hg
  have h₂ : ∀ᵐ z ∂pairs n, ∀ᶠ k in atTop, g k z.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hg
  have h := (measurePreserving_prod_add (volume:Measure X) volume).quasiMeasurePreserving.ae h₂
  filter_upwards [h₁,h] with z ha hb
  change ∀ᶠ k in atTop, g k (z.1+z.2) = 0 at hb
  filter_upwards [ha,hb] with k hk hk'
  simp [jump,hk,hk']

def Matches (S : Set X) (u f : X → ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ thickening δ S, f x = u x

structure Layers (s : ℝ) (S : Set X) (u : X → ℝ) (g : ℕ → X → ℝ) (B : ℝ) : Prop where
  reg : ∀ i, Whole s (g i)
  cost : ∀ i, energy s (g i) ≤ B
  localEq : ∀ i, Matches S u (g i)
  fades : Fades volume g

theorem Layers.sum {g : ℕ → X → ℝ} (hg : Layers s S u g B) (m : ℕ) :
    ∃ f, Whole s f ∧ Matches S (fun y => (m:ℝ)*u y) f ∧
      energy s f ≤ m*(2*B+2) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,?_,⟨1,one_pos,by simp⟩,?_⟩
    · simpa using (hg.reg 0).scale 0
    · simp [energy,sq,jump]
  | succ m ih =>
    obtain ⟨f,hf,⟨δ,hδ,hF⟩,he⟩ := ih
    obtain ⟨i,h₁,h₂⟩ := ((sq_eventually hf.field (fun k => (hg.reg k).field) hg.fades).and
      (sq_eventually hf.diff (fun k => (hg.reg k).diff) (pair_fades hg.fades s))).exists
    obtain ⟨r,hr,hG⟩ := hg.localEq i
    refine ⟨f+g i,hf.add (hg.reg i),⟨min δ r,lt_min hδ hr,?_⟩,?_⟩
    · intro x hx
      rw [Pi.add_apply,hF x (thickening_mono (min_le_left _ _) S hx),
        hG x (thickening_mono (min_le_right _ _) S hx),Nat.cast_succ]
      simp only [add_mul,one_mul]
    · have hc := hg.cost i
      unfold energy at *
      rw [jump_add,Nat.cast_succ]
      linarith

theorem Layers.small {g : ℕ → X → ℝ} (hg : Layers s S u g B) (he : 0 < ε) :
    ∃ f, Whole s f ∧ Matches S u f ∧ energy s f < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*B+2)/ε)
  have hn := (energy_nn _ _).trans (hg.cost 0)
  have hp : 0 < (m:ℝ) := lt_trans (by positivity) hm
  obtain ⟨g',hh,⟨δ,hδ,hf⟩,hc⟩ := hg.sum m
  refine ⟨_,hh.scale (m:ℝ)⁻¹,⟨δ,hδ,?_⟩,?_⟩
  · intro y hy
    exact (congrArg ((m:ℝ)⁻¹ * ·) (hf y hy)).trans (inv_mul_cancel_left₀ hp.ne' _)
  rw [energy_scale]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_lt ?_
  field_simp
  linarith only [(div_lt_iff₀ he).mp hm]

end NonLocalLib.Application.E8.Boundary
