module

public import NonLocalLib.Kernel.SliceRepresentation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The two one-sided essential limits differ by exactly the mass of the atom -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

def leftSide (t : ℝ) := 𝓝[<] t ⊓ ae (volume : Measure ℝ)
def rightSide (t : ℝ) := 𝓝[>] t ⊓ ae (volume : Measure ℝ)

theorem one_side {F : Filter ℝ} (h : ∀ s ∈ F, ∃ A B : ℝ, A < B ∧ Ioo A B ⊆ s) :
    (F ⊓ ae (volume : Measure ℝ)).NeBot := by
  refine ⟨fun hb => ?_⟩
  obtain ⟨s,hs,r,hr,he⟩ := Filter.mem_inf_iff.mp
    (show (∅ : Set ℝ) ∈ F ⊓ ae (volume : Measure ℝ) by rw [hb]; simp)
  obtain ⟨a,b,hab,hi⟩ := h s hs
  have hc : volume rᶜ = 0 := hr
  have hp := (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr hab)).trans_le (measure_mono hi)
  rw [← measure_inter_conull hc,← he,measure_empty] at hp
  exact lt_irrefl _ hp

theorem leftSide_ne (t : ℝ) : (leftSide t).NeBot := by
  apply one_side
  intro s hs
  obtain ⟨a,ha,h⟩ := (nhdsLT_basis t).mem_iff.mp hs
  exact ⟨a,t,ha,h⟩

theorem rightSide_ne (t : ℝ) : (rightSide t).NeBot := by
  apply one_side
  intro s hs
  obtain ⟨b,hb,h⟩ := (nhdsGT_basis t).mem_iff.mp hs
  exact ⟨t,b,hb,h⟩

theorem local_ae {F : Filter ℝ} (hF : F ≤ 𝓝 t) (ht : t ∈ Ioo A B)
    (h : ∀ᵐ x ∂volume.restrict (Ioo A B), u x = v x) :
    u =ᶠ[F ⊓ ae (volume : Measure ℝ)] v := by
  rw [ae_restrict_iff' measurableSet_Ioo] at h
  have hm := eventually_mem_set.mpr (hF (isOpen_Ioo.mem_nhds ht))
  exact ((hm.filter_mono inf_le_left).and (h.filter_mono inf_le_right)).mono
    fun x hx => hx.2 hx.1

theorem Derivative.traces (R : Derivative D u) (hD : IsOpen D) (hu : IntegrableOn u D)
    (ht : t ∈ D) :
    ∃ y : ℝ, Tendsto u (leftSide t) (𝓝 y) ∧ Tendsto u (rightSide t) (𝓝 (y+R.size t)) := by
  obtain ⟨A,B,H⟩ := R.near hD ht
  obtain ⟨c,hc⟩ := H.representation hu
  have hp := (primitive_ac R.g A B).continuousOn
  rw [uIcc_of_le (H.mem.1.trans H.mem.2).le] at hp
  have hh := (hp.continuousAt (Icc_mem_nhds H.mem.1 H.mem.2)).add_const c
  refine ⟨primitive R.g A t+c,?_,?_⟩
  · refine (hh.tendsto.mono_left (inf_le_left.trans nhdsWithin_le_nhds)).congr' ?_
    have hl := local_ae (F := 𝓝[<] t) nhdsWithin_le_nhds H.mem hc
    have ht' : ∀ᶠ x in leftSide t, x < t :=
      (eventually_mem_set.mpr (self_mem_nhdsWithin (a := t) (s := Iio t))).filter_mono inf_le_left
    filter_upwards [hl,ht'] with x hx hy
    simp [hx,stepAt_value,hy.not_gt]
  · refine ((hh.add_const (R.size t)).tendsto.mono_left
      (inf_le_left.trans nhdsWithin_le_nhds)).congr' ?_
    have hr := local_ae (F := 𝓝[>] t) nhdsWithin_le_nhds H.mem hc
    have ht' : ∀ᶠ x in rightSide t, t < x :=
      (eventually_mem_set.mpr (self_mem_nhdsWithin (a := t) (s := Ioi t))).filter_mono inf_le_left
    filter_upwards [hr,ht'] with x hx hy
    simp [hx,stepAt_value,hy]

#print axioms one_side
#print axioms leftSide_ne
#print axioms rightSide_ne
#print axioms local_ae
#print axioms Derivative.traces
end NonLocalLib.Kernel.SliceLimit
