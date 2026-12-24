module

public import NonLocalLib.Kernel.DenseEvolution
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# T2 · uniform local convergence beyond the BV class

Use one finite time window and one spatial observation set.
Input data have the global L¹ metric, while the output at each
time uses L¹ on that set. The argument applies separately to
a fixed positive horizon and to a joint vanishing sequence.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Limits
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.DenseEvolution

abbrev Input := Lp ℝ 1 (volume : Measure ℝ)
abbrev Local (K : Set ℝ) := Lp ℝ 1 (volume.restrict K)
abbrev Window (T : ℝ) := Icc (0 : ℝ) T
abbrev GridFamily (X : Type) (K : Set ℝ) (T : ℝ) := ℕ → X → Window T → Local K

variable {T : ℝ} {K : Set ℝ} {X : Type} [MetricSpace X]

def Identifies (U : GridFamily X K T) (P : X → (Window T → Local K) → Prop) : Prop :=
  ∀ x v, Uniform (fun n => U n x) v → P x v

def ConvergesTo (U : GridFamily X K T) (P : X → (Window T → Local K) → Prop) : Prop :=
  ∃ V : X → Window T → Local K,
    (∀ x, P x (V x) ∧ Uniform (fun n => U n x) (V x)) ∧
    (∀ x y t, dist (V x t) (V y t) ≤ dist x y)

theorem identified_limit (U : GridFamily X K T) (P : X → (Window T → Local K) → Prop)
    (D : Set X) (hd : Dense D) (hu : Stable U) (hp : Identifies U P)
    (bv : ∀ x ∈ D, ∃ v, Uniform (fun n => U n x) v) :
    ConvergesTo U P := by
  obtain ⟨V,h,s,_⟩ := NonLocalLib.Kernel.DenseEvolution.extend hd hu bv
  exact ⟨V,fun x => ⟨hp x _ (h x),h x⟩,s⟩

-- claim: T2-result-5@2
/-- Theorem 4.3, density argument in the local L¹ norm uniformly
in time. Starting with the two BV convergence statements and
contractions, pass to every datum in the prescribed L¹ class.
The two entropy identifications and BV compactness are inputs.
There is no relation between the indices of the two sequences. -/
theorem both_limits (data : Set Input) (bv : Set data) (hd : Dense bv)
    (fixed shrinking : GridFamily data K T)
    (nonlocalSolution localSolution : data → (Window T → Local K) → Prop)
    (hf : Stable fixed) (hs : Stable shrinking)
    (pf : Identifies fixed nonlocalSolution) (ps : Identifies shrinking localSolution)
    (cf : ∀ x ∈ bv, ∃ v, Uniform (fun n => fixed n x) v)
    (cs : ∀ x ∈ bv, ∃ v, Uniform (fun n => shrinking n x) v) :
    ConvergesTo fixed nonlocalSolution ∧ ConvergesTo shrinking localSolution :=
  ⟨identified_limit fixed _ bv hd hf pf cf,identified_limit shrinking _ bv hd hs ps cs⟩

/-- Contraction bounds extend local limits on a dense set to a
prescribed limiting solution. The solution maps are separate
from the grid approximants. -/
theorem horizon_limit {D : Set X} (hd : Dense D)
    (U : GridFamily X K T) (V : X → Window T → Local K)
    (hu : Stable U) (hv : ∀ x y t, dist (V x t) (V y t) ≤ dist x y)
    (h : ∀ x ∈ D, Uniform (fun n => U n x) (V x)) :
    ∀ x, Uniform (fun n => U n x) (V x) := by
  intro x ε hε
  obtain ⟨y,hy,close⟩ := hd.exists_dist_lt x (show 0 < ε/3 by linarith)
  filter_upwards [h y hy (ε/3) (by linarith)] with n hn
  intro t
  have h₁ := dist_triangle (U n x t) (U n y t) (V y t)
  have h₂ := dist_triangle (U n x t) (V y t) (V x t)
  rw [dist_comm (V y t)] at h₂
  linarith only [h₁,h₂,hu n x y t,hv x y t,close,hn t]

-- claim: T2-result-1@2
/-- A stability model for the abstract. If each positive-horizon
solution is obtained as a uniform limit of contractive grids,
its contraction passes to the limit. Vanishing-horizon convergence
on a dense class then suffices. This model neither constructs an
entropy solution from the flux nor proves consistency of the grids. -/
theorem transfer (D : Set X) (hd : Dense D)
    (U : ℕ → GridFamily X K T) (V : GridFamily X K T)
    (W : X → Window T → Local K)
    (hu : ∀ k, Stable (U k))
    (approximate : ∀ k x, Uniform (fun n => U k n x) (V k x))
    (hw : ∀ x y t, dist (W x t) (W y t) ≤ dist x y)
    (close : ∀ x ∈ D, Uniform (fun k => V k x) (W x)) :
    Stable V ∧ ∀ x, Uniform (fun k => V k x) (W x) := by
  have hv : Stable V := fun k => limit_stable (hu k) (approximate k)
  exact ⟨hv,horizon_limit hd V W hv hw close⟩

#print axioms both_limits
#print axioms transfer
end NonLocalLib.Application.T2.Limits
