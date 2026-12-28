module

public import NonLocalLib.Kernel.TimeShadow
public import NonLocalLib.Kernel.CadlagCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Testing local J1 closed sets by finite observations

The finite-dimensional test set is a closed subset of a product of
state spaces. If a fixed cadlag path passes the tests on arbitrarily
fine grids with unbounded horizons, it belongs to the original closed
set. No process tightness theorem enters this reduction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {C : Set (ℝ → E)}

def shadow (C : Set (ℝ → E)) (ε h : ℝ) (n : ℕ) :=
  closure (sample h n '' {y | y ∈ C ∧ Cells y ε h n})

theorem nearby (ha : 0 < a) (hh : 0 < h) (he : 0 < ε)
    (hx : Cells x a h n) {m : ℕ} (hn : n ≤ m) (ht : T < tick h n-h)
    (hu : 2*h ≤ δ) (hd : a+ε+ε ≤ δ)
    (hy : sample h m x ∈ shadow C ε h m) : ∃ y ∈ C, Near T δ x y := by
  obtain ⟨_,⟨y,⟨hC,hc⟩,rfl⟩,hxy⟩ := Metric.mem_closure_iff.mp hy ε he
  have h' : Cells y ε h n := fun i hi => hc i (hi.trans_le hn)
  obtain ⟨s,hs⟩ := hx.marks hh ha
  obtain ⟨t,ht'⟩ := h'.marks hh he
  refine ⟨y,hC,match_marks hs ht' (c := ε) ?_ ht hu hd⟩
  intro i hi
  exact (dist_le_pi_dist (sample h m x) (sample h m y) (⟨i,by omega⟩ : Fin (m+1))).trans hxy.le

theorem outside (hC : ClosedJ C) (hx : IsCadlag x) (ho : x ∉ C) :
    ∃ L > 0, ∃ d > 0, ∀ ε ∈ Ioo (0:ℝ) d, ∀ h ∈ Ioo (0:ℝ) d,
      ∀ n, L ≤ tick h n → sample h n x ∉ shadow C ε h n := by
  have hh := mt (hC x hx) ho
  push Not at hh
  obtain ⟨T,hT,δ,hδ,hn⟩ := hh
  obtain ⟨q,hq,hq'⟩ := compact_cells hx (show 0 < δ/3 by positivity) (T+2)
  refine ⟨T+2,by positivity,min q (min (δ/3) (1/2)),by positivity,?_⟩
  rintro ε ⟨he,he'⟩ h ⟨hp,hp'⟩ n hnt hy
  have ha := (lt_min_iff.mp hp').1
  have hb := (lt_min_iff.mp (lt_min_iff.mp hp').2)
  have hd := (lt_min_iff.mp (lt_min_iff.mp he').2).1
  obtain ⟨i,hi,h₁,h₂⟩ := bracket (s := tick h) (u := T+1)
    (by rw [zero_tick]; positivity) (lt_of_lt_of_le (by linarith) hnt)
  rw [tick_succ] at h₂
  have hf := hq' h ⟨hp,ha⟩ i (by linarith)
  obtain ⟨y,hcy,hne⟩ := nearby (T := T) (δ := δ) (by positivity) hp he hf hi.le
    (by linarith [hb.2]) (by linarith [hb.1]) (by linarith) hy
  exact hn y hcy hne

#print axioms outside

end NonLocalLib.Kernel.Skorokhod
