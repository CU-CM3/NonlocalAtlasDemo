module

public import NonLocalLib.Application.M10Data
public import NonLocalLib.Kernel.DirectionalMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M10, hypotheses H1–H4 and (2.19), (2.21)–(2.22)

The radial mass in H2 is fixed by the directional second moment of
surface area. All velocities, velocity derivatives, divergences and
smooth perturbations used in this example vanish identically.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

def Normal (d : ℕ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∃ i : Fin d, i.val = 0 ∧ Family d (diameter d) (target i) ρ

theorem samples (hd : 0 < d) : ∃ ρ, Normal d ρ := by
  obtain ⟨ρ,hρ,_⟩ := kernels hd (target_pos (⟨0,hd⟩ : Fin d))
  exact ⟨ρ,⟨0,hd⟩,rfl,hρ⟩

theorem Normal.positive {ρ : ℝ → ℝ → ℝ} (h : Normal d ρ) {ε : ℝ} (he : 0 < ε) :
    ∀ x y, 0 ≤ bond d ρ ε x y := by
  obtain ⟨_,_,hρ⟩ := h
  exact bond_nonneg hρ he

theorem graph_conditions :
    Nondecreasing Supports ∧
    (∀ r a, (∀ s b, Supports s b → 0 ≤ (a-b)*(r-s)) → Supports r a) ∧
    Supports 0 0 ∧ {r : ℝ | ∃ a, Supports r a} = univ ∧
    ConvexOn ℝ univ (fun x : ℝ => |x|) ∧ Continuous (fun x : ℝ => |x|) ∧
    (∀ x : ℝ, 0 ≤ |x|) ∧ LipschitzWith 1 (fun _ : ℝ => (0 : ℝ)) :=
  ⟨graph_mono,fun _ _ h => maximal h,potential.2.2.2,full_domain,
    potential.1,potential.2.1,potential.2.2.1,(LipschitzWith.const _).weaken zero_le_one⟩

abbrev Speed (d : ℕ) (p : ℝ≥0∞) := Lp (Ambient d) p (prob d)

local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

def NoDrift (d : ℕ) : Prop :=
  MemLp (fun _ : ℝ => (0 : Speed d ∞)) 2 (time 1) ∧
  MemLp (fun _ : ℝ => (0 : Speed d 3)) 2 (time 1) ∧
  (∀ t, HasDerivAt (fun _ : ℝ => (0 : Speed d 3)) 0 t) ∧
  MemLp (fun _ : ℝ => (0 : Speed d ∞)) ∞ (time 1) ∧
  MemLp (fun _ : ℝ => (0 : Lp ℝ 3 (prob d))) ∞ (time 1) ∧
  ∀ i : Fin d, ∀ n : Mode d, symbol i n * coef (0 : Field d) n = 0

theorem no_drift (d : ℕ) : NoDrift d :=
  ⟨memLp_const _,memLp_const _,fun _ => hasDerivAt_const _ _,memLp_const _,
    memLp_const _,fun i n => by rw [coef_zero,mul_zero]⟩

end NonLocalLib.Application.M10.Flow
