module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasGood
public import NonLocalLib.Application.G8DebiasMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Interior screening of the empirical moment event
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {f : Vec d → ℝ} {b B h δ : ℝ} {S : Set (Vec d)} {η : ℝ → ℝ}

def size (m B b : ℝ) := m + factor m B b

theorem size_pos (R : Radial η B) (o : Fin d) (hb : 0 < b) :
    0 < size (profile R o).mass B b :=
  add_pos_of_nonneg_of_pos measureReal_nonneg (factor_pos R o hb)

theorem good (H : Patch f S b h) (hh : 0 < h) (R : Radial η B)
    (o : Fin d) (hδ : 0 < δ) (hd : δ*h ≤ 1)
    {n : ℕ} {z : Fin n → Vec d} {i : Fin n} (hx : z i ∈ S)
    (he : ∀ k, |(chart H hh R o).empirical z i k-(chart H hh R o).limit (z i) k| ≤
        factor (profile R o).mass B b * (δ*h)) :
    Unbiased (chart H hh R o) z i (size (profile R o).mass B b) δ := by
  let A := chart H hh R o
  let K := factor (profile R o).mass B b
  have h0 : K ≤ size (profile R o).mass B b :=
    le_add_of_nonneg_left measureReal_nonneg
  have ha : A.f (z i) = 1 := ite_eq_left hx
  have hg (k : Fin d) : A.g (z i) k = 0 := rfl
  change ∀ k, |A.empirical z i k-A.limit (z i) k| ≤ K * (δ*h) at he
  constructor
  · have hc := he none
    have hd' : A.empirical z i none = NonLocalLib.Application.G7Tests.degree A z i := by
      simp [Chart.empirical,Chart.score,term,NonLocalLib.Application.G7Tests.degree]
    rw [hd',Chart.limit,ha,mul_one] at hc
    have hK : 0 ≤ K := (factor_pos R o H.pos).le
    change NonLocalLib.Application.G7Tests.degree A z i ≤ (profile R o).mass + K
    linarith [(abs_le.mp hc).2,mul_le_of_le_one_right hK hd]
  · intro k
    have hc := he (some (k,none))
    rw [Chart.limit,hg,mul_zero,mul_zero,sub_zero] at hc
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_right h0 (by positivity))
  intro k l
  have hc := he (some (k,some l))
  rw [Chart.limit,ha,mul_one] at hc
  rw [mul_assoc (size _ _ _)]
  exact hc.trans (mul_le_mul_of_nonneg_right h0 (by positivity))

theorem event [IsProbabilityMeasure (law f)] (H : Patch f S b h) (hh : 0 < h)
    (R : Radial η B) (o : Fin d) (hδ : 0 < δ) (hd : δ*h ≤ 1) (n : ℕ) :
    ∃ U : Set (Fin (n+1) → Vec d), MeasurableSet U ∧
      1 - miss (n+1) d h δ ≤ (G7Sampling.sample (law f) (n+1)).real U ∧
      ∀ z ∈ U, ∀ i, z i ∈ S →
        Unbiased (chart H hh R o) z i (size (profile R o).mass B b) δ := by
  obtain ⟨U,hm,hs,he⟩ := moments H hh R o hδ hd n
  exact ⟨U,hm,hs,fun z hz i hx => good H hh R o hδ hd hx (he z hz i)⟩

end NonLocalLib.Application.G8.Debias
