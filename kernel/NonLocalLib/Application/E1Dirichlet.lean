module

public import NonLocalLib.Application.E1Variation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E1 · Existence, uniqueness and the weak equation for p > 1

Di Castro, Kuusi and Palatucci, published version 2016, PDF pp. 5–6,
(2.3)–(2.6) and Theorem 2.3.
https://www.numdam.org/item/AIHPC_2016__33_5_1279_0.pdf
SHA256 465a018a97cdbc82d19867fef7d7066997676607fc7c044ae009bf435aea175d.

Use whole-space Sobolev representatives with prescribed values almost
everywhere outside the bounded open domain. The zero-data test class
uses this same exterior convention. The proof excludes p = 1, where a
single-valued derivative of the absolute value at zero is unavailable.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1Dirichlet
open MeasureTheory Real Set Filter Topology E1Range E12Energy E1Admissible
open E1Variation E1Best
open scoped ENNReal

variable {p a s Λ l : ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    {g u v : E → ℝ} {Ω : Set E} {K : E → E → ℝ}

/-- Equation (2.6), tested on the entire zero-exterior space. -/
def Solution (μ : Measure E) (Ω : Set E) (p a : ℝ) (K : E → E → ℝ) (u : E → ℝ) :=
  ∀ v : E → ℝ, Admissible μ Ω p a 0 v → pairing μ p K u v = 0

theorem Euler (hp : 1 < p) (hK : Upper μ a Λ K) (hu : Admissible μ Ω p a g u)
    (hmin : Minimizer μ Ω p a K g u) : Solution μ Ω p a K u := by
  intro v hv
  have h (t : ℝ) : 0 ≤ t*pairing μ p K (line u v t) v := by
    have ha := line_admissible hp hu hv t
    have he (x : E) : line u v t x-u x = t*v x := by rw [line,add_sub_cancel_left]
    have h₁ := (sub_nonneg.mpr (hmin _ ha)).trans (secant hp hK ha.1 hv.1 hu.1 he)
    rw [mul_assoc] at h₁
    exact nonneg_of_mul_nonneg_right h₁ (zero_lt_one.trans hp)
  have ht : Tendsto (fun t => pairing μ p K (line u v t) v) (𝓝 (0:ℝ))
      (𝓝 (pairing μ p K u v)) := by
    have h₀ : line u v 0 = u := by funext x; simp [line]
    have hh := (moving hp hK hu.1 hv.1).tendsto
    rwa [h₀] at hh
  apply le_antisymm
  · apply le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ))))
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact not_lt.mp fun hpos => (mul_neg_of_neg_of_pos (show t < 0 from ht') hpos).not_ge (h t)
  apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact nonneg_of_mul_nonneg_right (h t) ht'

theorem minimal (hp : 1 < p) (hK : Upper μ a Λ K) (hu : Admissible μ Ω p a g u)
    (h : Solution μ Ω p a K u) : Minimizer μ Ω p a K g u := by
  intro w hw
  let v := line u w (-1)
  have hv : Admissible μ Ω p a 0 v := by
    refine ⟨line_mem hp hu.1 hw.1 _,?_⟩
    filter_upwards [hu.2,hw.2] with x hx hy
    intro he
    simp only [v,line,hx he,hy he,Pi.zero_apply,neg_one_mul,add_neg_cancel]
  have he (x : E) : u x-w x = 1*v x := by unfold v line; ring
  have hs := secant hp hK hu.1 hv.1 hw.1 he
  rw [h v hv,mul_zero] at hs
  exact sub_nonpos.mp hs

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

-- claim: E1-t2-3@2
/-- In the differentiable range the energy has a unique minimizer
up to equality almost everywhere. Its variational characterization
holds for every member of the admissible class. -/
theorem dirichlet [μ.IsAddHaarMeasure] (hs : s ∈ Ioo (0:ℝ) 1) (hp : 1 < p)
    (hΩ : IsOpen Ω) (hD : Bornology.IsBounded Ω) (hg : Space μ p (order E s p) g)
    (hl : 0 < l) (hΛ : l ≤ Λ) (hm : Measurable (fun z : E × E => K z.1 z.2))
    (hn : ∀ x y, 0 ≤ K x y)
    (hb : ∀ᵐ z ∂μ.prod μ, l ≤ K z.1 z.2 * ‖z.1-z.2‖^(order E s p) ∧
        K z.1 z.2 * ‖z.1-z.2‖^(order E s p) ≤ Λ) :
    (∃ u, Admissible μ Ω p (order E s p) g u ∧ Minimizer μ Ω p (order E s p) K g u ∧
      ∀ v, Admissible μ Ω p (order E s p) g v → Minimizer μ Ω p (order E s p) K g v →
        u =ᵐ[μ] v) ∧
    ∀ u, Admissible μ Ω p (order E s p) g u →
      (Minimizer μ Ω p (order E s p) K g u ↔ Solution μ Ω p (order E s p) K u) := by
  have ha : 0 < order E s p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (mul_pos hs.1 (zero_lt_one.trans hp))
  have hK : Elliptic μ (order E s p) l Λ K := by
    refine ⟨⟨hl.le.trans hΛ,hm,hn,hb.mono fun _ h => (E1Interior.compare hl ha h).2⟩,
      ?_,hl,hb.mono fun _ h => (E1Interior.compare hl ha h).1⟩
    filter_upwards [hb] with z hz
    exact pos_of_mul_pos_left (hl.trans_le hz.1) (rpow_nonneg (norm_nonneg _) _)
  have hΩ' : μ Ωᶜ ≠ 0 := by
    have hfin : μ Ω ≠ ∞ := hD.measure_lt_top.ne
    rw [measure_compl hΩ.measurableSet hfin,measure_univ_of_isAddLeftInvariant,
      ENNReal.top_sub hfin]
    exact ENNReal.top_ne_zero
  have hq : Power p (ENNReal.ofReal p) :=
    ⟨hp,ENNReal.toReal_ofReal (zero_lt_one.trans hp).le⟩
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  exact ⟨existence ha hq hΩ.measurableSet hD hΩ' hg hK,fun _ hu =>
    ⟨Euler hp hK.upper hu,minimal hp hK.upper hu⟩⟩

#print axioms dirichlet

end NonLocalLib.Application.E1Dirichlet
