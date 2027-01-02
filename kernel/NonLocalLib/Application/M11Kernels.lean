module

public import NonLocalLib.Kernel.EvenRadialMass
public import NonLocalLib.Kernel.RegionNeumann
public import NonLocalLib.Kernel.PhaseTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, a Neumann domain with the even kernels of (2.1)

The region may be any nonempty bounded open set, in particular a
smooth bounded domain. Time is [0,1]. Both the smooth part of the
potential and the forcing are identically zero.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Limit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RegionField RadialMass
open AbsoluteGraph SelectionLimit PhaseTests

variable {d : ℕ} (D : Region d)

abbrev Kernel (d : ℕ) := Ambient d → Ambient d → ℝ

def Normal (d : ℕ) (ρ : ℝ → ℝ → ℝ) := ∃ i : Fin d, i.val = 0 ∧ EvenFamily d (target i) ρ

def kernel (d : ℕ) (ρ : ℝ → ℝ → ℝ) (ε : ℝ) : Kernel d :=
  fun x y => ρ ε ‖x-y‖ / ‖x-y‖^2

theorem sample (hd : 0 < d) : ∃ ρ, Normal d ρ := by
  let i : Fin d := ⟨0,hd⟩
  have h := profile_family d zero_lt_one (target_pos i)
  exact ⟨_,i,rfl,even_family h⟩

theorem Normal.nonneg {ρ : ℝ → ℝ → ℝ} (h : Normal d ρ) {ε : ℝ} (he : 0 < ε) :
    ∀ x y, 0 ≤ kernel d ρ ε x y := by
  obtain ⟨_,_,hf⟩ := h
  exact fun _ _ => div_nonneg (hf.positive _ he _) (sq_nonneg _)

theorem symmetry (ρ : ℝ → ℝ → ℝ) (ε : ℝ) (x y : Ambient d) :
    kernel d ρ ε x y = kernel d ρ ε y x := by unfold kernel; rw [norm_sub_rev]

def Setup (d : ℕ) : Prop :=
  (d = 2 ∨ d = 3) ∧ (∃ ρ, Normal d ρ) ∧ Nondecreasing Supports ∧
  (∀ r a, (∀ s b, Supports s b → 0 ≤ (a-b)*(r-s)) → Supports r a) ∧
  Supports 0 0 ∧ {r : ℝ | ∃ a, Supports r a} = univ ∧
  ConvexOn ℝ univ (fun x : ℝ => |x|) ∧ Continuous (fun x : ℝ => |x|) ∧
  (∀ x : ℝ, 0 ≤ |x|) ∧ LipschitzWith 1 (fun _ : ℝ => (0 : ℝ))

theorem mono_graph : Nondecreasing Supports := fun _ _ _ _ ha hb => AbsoluteGraph.mono ha hb

theorem setup (hd : d = 2 ∨ d = 3) : Setup d :=
  ⟨hd,sample (by omega),mono_graph,fun _ _ h => maximal h,potential.2.2.2,full_domain,
    potential.1,potential.2.1,potential.2.2.1,(LipschitzWith.const _).weaken zero_le_one⟩

def Viscosity (τ : ℝ) (ν : ℝ → ℝ) : Prop :=
  0 ≤ τ ∧ (∀ ε, 0 < ε → 0 < ν ε) ∧ Tendsto ν (𝓝[>] 0) (𝓝 τ)

theorem positive_example : Viscosity 1 (fun _ => 1) :=
  ⟨zero_le_one,fun _ _ => zero_lt_one,tendsto_const_nhds⟩

theorem pure_example : Viscosity 0 id :=
  ⟨le_rfl,fun _ h => h,tendsto_id.mono_left nhdsWithin_le_nhds⟩

def ZeroLoad (D : Region d) : Prop :=
  MemLp (fun _ : ℝ => (0 : Field D)) 2 (time 1) ∧
  (∀ t, HasDerivAt (fun _ : ℝ => (0 : Field D)) 0 t) ∧
  weakLimit (fun _ => (0 : Times 2 (Field D))) 0

theorem zero_load : ZeroLoad D :=
  ⟨memLp_const _,fun _ => hasDerivAt_const _ _,fun _ => tendsto_const_nhds⟩

end NonLocalLib.Application.M11.Limit
