module

public import NonLocalLib.Application.H9ContinueVolterraModes
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Recover the source from its weak derivatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

variable [CompleteSpace E] {Y : ℕ → ℝ → E}

def forced (M : Submodule ℂ (E × E)) (m : ℕ) (α : ℝ) (Av Ab : E)
    (Y : ℕ → ℝ → E) (r : ℝ) :=
  impulse M 1 α r Av + impulse M 2 α r Ab +
    (∑ i ∈ range m, impulse M (i+1) α r (Y i 0)) + duhamel (impulse M m α) (Y m) r

theorem PulseLaw.forcing (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) (ht : 0 < t) (hY : WeakTimeDerivatives Y m t)
    (hD : IntegrableOn (Y m) (Ioo 0 t)) (Av Ab : E) :
    PulseLaw M α t (forced M m α Av Ab Y) (fun r => Av + (r:ℂ) • Ab + Y 0 r) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h₁ := (PulseLaw.mode h hm ht 0 Av).add (PulseLaw.mode h hm ht 1 Ab)
  have h₂ := PulseLaw.sum (U := fun i r => impulse M (i+1) α r (Y i 0))
    (F := fun i r => divided i r • Y i 0) (j+1) (fun i => PulseLaw.mode h hm ht i (Y i 0))
  have h₃ := PulseLaw.remainder h hm ht j hD
  refine ((h₁.add h₂).add h₃).congr (fun _ _ => rfl) ?_ ht
  intro r hr
  rw [hY.taylor hD ⟨hr.1.le,hr.2⟩ (Nat.lt_succ_self j),sum_range_succ']
  simp only [divided,init,pow_zero,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,
    one_smul,pow_one]
  abel

theorem forced_exact (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) (ht : 0 < t) (v Av b Ab : E) (Y : ℕ → ℝ → E) :
    v + (t:ℂ) • b + forced M m α Av Ab Y t = mild M m α θ v Av b Ab Y t := by
  rw [forced,mild,impulse_exact h hm le_rfl ht,impulse_exact h hm (by decide : 1 ≤ 2) ht]
  congr 2
  · congr 1
    exact sum_congr rfl (fun i _ => by rw [impulse_exact h hm (Nat.succ_pos i) ht])
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [impulse_exact h hm hn (sub_pos.mpr hr.2)]

theorem PulseLaw.mild_increment (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) (ht : 0 < t) (hY : WeakTimeDerivatives Y m t)
    (hD : IntegrableOn (Y m) (Ioo 0 t)) (v Av b Ab : E) :
    PulseLaw M α t (fun r => mild M m α θ v Av b Ab Y r - (v + (r:ℂ) • b))
      (fun r => Av + (r:ℂ) • Ab + Y 0 r) := by
  refine (PulseLaw.forcing h hm hn ht hY hD Av Ab).congr ?_ (fun _ _ => rfl) ht
  intro r hr
  rw [← forced_exact h hm hn hr.1,add_sub_cancel_left]

#print axioms PulseLaw.mild_increment

end NonLocalLib.Application.H9Continue
