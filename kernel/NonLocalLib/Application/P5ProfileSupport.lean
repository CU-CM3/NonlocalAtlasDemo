module

public import NonLocalLib.Application.P5StrongEmbedding

/-!
# P5 · Radial hypotheses for the compactness result

Mengesha and Du, Lemma 2.8 of the author manuscript and Lemma 2.11 of
the 2014 journal edition, p. 170, DOI 10.1017/S0308210512001436.
The former uses monotonicity of the second-moment profile. The latter
uses monotonicity of the original profile. Only positive radii matter.
The limit in (2.5) does not by itself rule out a vanishing denominator
under the total division convention. Here the support hypothesis and
monotonicity supply strict interior positivity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω U : Set (V d)} {σ : ℝ}

theorem profile_antitone (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (h : AntitoneOn (hat ρ) (Ioi 0)) : AntitoneOn ρ (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx')
  calc
    x ^ 2 * ρ y ≤ y ^ 2 * ρ y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx'.le hxy 2)
        (hp y (hx'.le.trans hxy))
    _ ≤ x ^ 2 * ρ x := h hx hy hxy

theorem positive_inside (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (h : AntitoneOn ρ (Ioi 0)) (hs : Ioo 0 σ ⊆ tsupport ρ)
    {r : ℝ} (hr : 0 < r) (hrσ : r < σ) : 0 < ρ r := by
  obtain ⟨u, hru, huσ⟩ := exists_between hrσ
  have hu : u ∈ closure (Function.support ρ) := hs ⟨hr.trans hru, huσ⟩
  obtain ⟨v, ⟨hv, _⟩, hvρ⟩ := _root_.mem_closure_iff.mp hu (Ioo r σ) isOpen_Ioo ⟨hru, huσ⟩
  have hv' : 0 < v := hr.trans hv
  exact lt_of_lt_of_le ((hp v hv'.le).lt_of_ne (Ne.symm hvρ)) (h hr hv' hv.le)

theorem interior_mass [NeZero d] (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (h : AntitoneOn ρ (Ioi 0)) (hσ : 0 < σ)
    (hs : Ioo 0 σ ⊆ tsupport ρ) : PositiveMass d ρ := by
  intro D hD
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hD hσ)
  let B := {z : V d | ‖z‖ ∈ Ioo 0 (min D σ)}
  have hB : IsOpen B := isOpen_Ioo.preimage continuous_norm
  obtain ⟨z, hz⟩ := exists_norm_eq (V d) hr.le
  have hne : B.Nonempty := by
    refine ⟨z, ?_⟩
    change ‖z‖ ∈ Ioo 0 (min D σ)
    rw [hz]
    exact ⟨hr, hr'⟩
  refine lt_of_lt_of_le (hB.measure_pos volume hne) (measure_mono ?_)
  rintro y ⟨hy, hy'⟩
  exact ⟨hy, (lt_min_iff.mp hy').1, positive_inside hp h hs hy (lt_min_iff.mp hy').2⟩

-- claim: P5-result-5@1
/-- Authors' version, Lemma 2.8, and journal Lemma 2.11.
For either stated monotonicity convention, derive the needed positive
mass on every punctured ball from topological support. Use the literal
second-moment integral in (2.5). The conclusion covers the closure of
all confined fields and thus the smooth core on the fixed interior. -/
theorem compact_from_support [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume)
    (hσ : 0 < σ) (hs : Ioo 0 σ ⊆ tsupport ρ)
    (h : AntitoneOn (hat ρ) (Ioi 0) ∨ AntitoneOn ρ (Ioi 0))
    (hr : Tendsto (fun ε : ℝ => ε ^ 2 /
      (∫ z in ball (0 : V d) ε, ‖z‖ ^ 2 * ρ ‖z‖)) (𝓝[>] 0) (𝓝 0))
    (v : ℕ → EnergySpace Ω ρ) (hv : ∀ n, constrained U (v n))
    {M : ℝ} (hM : ∀ n, ‖v n‖ ≤ M) :
    ∃ f : Lp (V d) 2 (fieldMeasure Ω), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (v (φ n)).val.fst) atTop (𝓝 f) := by
  have hm' : AntitoneOn ρ (Ioi 0) := h.elim (profile_antitone hp) id
  exact compact_embedding hΩ hb hc hi hme hp hm (interior_mass hp hm' hσ hs) hr v hv hM

#print axioms compact_from_support

end NonLocalLib.Application.P5
