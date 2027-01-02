module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimSum
public import NonLocalLib.Application.G8RimControl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · The boundary row violates the scale in (65) for a fixed test
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

open G7Sampling

variable {h C : ℝ} {n : ℕ}

def passes (n : ℕ) (C h : ℝ) : Set (Fin n → Plane) :=
  {z | ∀ i, 2*h < closest (z i) → closest (z i) ≤ (15/8)/4 →
    |Debias.graph z η h γ line (z i)-expected (z i)| ≤ C*tolerance h (closest (z i)-2*h)}

theorem gap (hc : 0 ≤ C) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/128 ∧ ∀ h ∈ Ioo (0:ℝ) a, ∀ n : ℕ, 0 < n →
      ∀ z : Fin n → Plane, (∀ i, z i ∈ Ω) → Enough h z → z ∉ passes n C h := by
  obtain ⟨M,hm,hb⟩ := bounded
  let K := M+C*constant
  have hk : 0 ≤ K := by unfold K constant; positivity
  let a := min ((1:ℝ)/128) (1/(512*(K+1)))
  refine ⟨a,by unfold a; positivity,min_le_left _ _,?_⟩
  rintro h ⟨hh,ha⟩ n hn z hz he hp
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => z i 0) Finset.univ_nonempty
  have htop (j : Fin n) := hi j (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := he.1
  have hx := extreme hh (hz i) (lt_of_lt_of_le (cap_coord hj) (htop j))
  have ht := (lt_min_iff.mp ha).1.le
  obtain ⟨hr,h1,h2⟩ := margin ht hx
  have hv := (abs_le.mp (hp i h1 (row hr).2)).2
  have he' := mul_le_mul_of_nonneg_left (controlled hh ht h2) hc
  have hu := row_sum hn hh he htop hx
  have hl : K < 1/(512*h) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [(lt_div_iff₀ (by positivity : 0 < 512*(K+1))).mp (lt_min_iff.mp ha).2]
  unfold K at hl
  linarith [(abs_le.mp (hb _ hr)).2]

theorem supported (n : ℕ) : ∀ᵐ z ∂sample μ n, ∀ j, z j ∈ Ω :=
  ae_all_iff.mpr fun j => (measurePreserving_eval (fun _ => μ) j).quasiMeasurePreserving.ae inside

theorem upper (hh : 0 < h) (ht : h ≤ 1/128)
    (hg : ∀ z : Fin (n+1) → Plane, (∀ i, z i ∈ Ω) → Enough h z → z ∉ passes (n+1) C h) :
    (sample μ (n+1)).real (passes (n+1) C h) ≤ loss (n+1) h := by
  obtain ⟨S,hm,hs,he⟩ := likely hh (by linarith) n
  have ha : passes (n+1) C h ≤ᵐ[sample μ (n+1)] Sᶜ := by
    filter_upwards [supported (n+1)] with z hz
    intro hm' hz'
    exact hg z hz (he z hz') hm'
  have hb : (sample μ (n+1)).real (passes (n+1) C h) ≤ (sample μ (n+1)).real Sᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ha)
  apply hb.trans
  rw [measureReal_compl hm,probReal_univ]
  linarith

end NonLocalLib.Application.G8.Rim
