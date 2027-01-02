module

public import NonLocalLib.Application.P5StrongEmbedding
public import NonLocalLib.Application.P5SmoothCore
public import NonLocalLib.Kernel.BondCompactMinimum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · The volume-constrained space of (2.4)

Mengesha and Du, journal edition (2014), p. 167. Close the smooth core in
the graph norm. Vanishing outside the prescribed interior follows by
approximation. The converse density assertion is unnecessary.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

def tests (Ω U : Set (V d)) : Submodule ℝ (H Ω) where
  carrier := smoothCore Ω U
  zero_mem' := by
    refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,Lp.coeFn_zero _ _ _⟩
    simp
  add_mem' := by
    rintro v u ⟨f,hf,hk,hs,he⟩ ⟨g,hg,hj,ht,hd⟩
    refine ⟨fun x => f x + g x,hf.add hg,hk.add hj,
      (tsupport_add f g).trans (union_subset hs ht),?_⟩
    filter_upwards [he,hd,Lp.coeFn_add v u] with x hx hy hz
    rw [hz,Pi.add_apply,hx,hy]
  smul_mem' := by
    rintro c v ⟨f,hf,hk,hs,he⟩
    refine ⟨fun x => c • f x,(contDiff_const (c:=c)).smul hf,
      hk.smul_left (f:=fun _ => c),(tsupport_smul_subset_right (fun _ => c) f).trans hs,?_⟩
    filter_upwards [he,Lp.coeFn_smul c v] with x hx hy
    rw [hy,Pi.smul_apply,hx]

def readField (Ω : Set (V d)) (ρ : ℝ → ℝ) : EnergySpace Ω ρ →L[ℝ] H Ω where
  toFun z := z.val.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (WithLp.continuous_fst 2 _ _).comp continuous_subtypeVal

abbrev admissible (Ω U : Set (V d)) (ρ : ℝ → ℝ) :=
  ((tests Ω U).comap (readField Ω ρ).toLinearMap).topologicalClosure

instance admissible_complete : CompleteSpace (admissible Ω U ρ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def disp (Ω U : Set (V d)) (ρ : ℝ → ℝ) : admissible Ω U ρ →L[ℝ] H Ω :=
  (readField Ω ρ).comp (admissible Ω U ρ).subtypeL

def strain (Ω U : Set (V d)) (ρ : ℝ → ℝ) :
    admissible Ω U ρ →L[ℝ] Lp ℝ 2 (both Ω) where
  toFun z := z.val.val.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (WithLp.continuous_snd 2 _ _).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)

theorem stays (z : admissible Ω U ρ) : constrained U z.val := by
  apply from_core
  apply closure_mono _ z.property
  intro v hv
  change v.val.fst ∈ smoothCore Ω U at hv
  obtain ⟨f,_,_,hs,he⟩ := hv
  exact ⟨f,(subset_tsupport _).trans hs,he⟩

theorem norm_split (z : admissible Ω U ρ) :
    ‖z‖ ^ 2 = ‖disp Ω U ρ z‖ ^ 2 + ‖strain Ω U ρ z‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z.val.val

end NonLocalLib.Application.P5
