module

public import NonLocalLib.Application.N15FractionalForm

/-!
# N15 · Energy error for the conforming approximation

Acosta and Borthagaray, arXiv:1507.08970v3 (2016), equations (2.1),
(2.2), (4.1), pp. 5–6 and 13, Lemma 5.1, PDF p. 19.
https://arxiv.org/pdf/1507.08970v3

The two weak equations use the same forcing and energy normalization.
The identity applies to any conforming trial set, including the piecewise
linear space. No mesh regularity or estimate on interpolation is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N15.Fractional
open MeasureTheory Set

variable {n : ℕ} {s : ℝ} {Ω : Set (Space n)} {u v f : Space n → ℝ}
    {W : Set (Space n → ℝ)}

/-- A weak equation for a single test function with its load well defined. -/
def Test (Ω : Set (Space n)) (s : ℝ) (f u w : Space n → ℝ) : Prop :=
  IntegrableOn (fun x => f x * w x) Ω volume ∧
  form Ω s u w = ∫ x in Ω, f x * w x

structure Exact (Ω : Set (Space n)) (s : ℝ) (f u : Space n → ℝ) : Prop where
  member : InV Ω s u
  weak : ∀ w, InV Ω s w → Test Ω s f u w

structure Discrete (Ω : Set (Space n)) (s : ℝ) (f v : Space n → ℝ)
    (W : Set (Space n → ℝ)) : Prop where
  conforming : ∀ w ∈ W, InV Ω s w
  member : v ∈ W
  weak : ∀ w ∈ W, Test Ω s f v w

/-- On measurable domains the energy agrees with the full-space
integral in the norm formula immediately below (2.2). -/
lemma form_global (hΩ : MeasurableSet Ω) (hu : InV Ω s u) (v : Space n → ℝ) :
    form Ω s u v = constant n s / 2 * ∫ z, density s u v z ∂pairs n := by
  have hQ : MeasurableSet (Q Ω) :=
    (hΩ.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hΩ)
  have h₁ : ∀ᵐ z ∂pairs n, z.1 ∉ Ω → u z.1 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hu.exterior
  have h₂ : ∀ᵐ z ∂pairs n, z.2 ∉ Ω → u z.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hu.exterior
  rw [form, ← integral_indicator hQ]
  congr 1
  apply integral_congr_ae
  filter_upwards [h₁,h₂] with z h₁ h₂
  by_cases h : z ∈ Q Ω
  · exact Set.indicator_of_mem h _
  · have hx : z.1 ∉ Ω := fun hx => h (.inl ⟨hx,mem_univ _⟩)
    have hy : z.2 ∉ Ω := fun hy => h (.inr ⟨mem_univ _,hy⟩)
    rw [Set.indicator_of_notMem h]
    simp [density,jump,h₁ hx,h₂ hy]

theorem orthogonality (hu : Exact Ω s f u) (hv : Discrete Ω s f v W) :
    ∀ w ∈ W, form Ω s w (u-v) = 0 := by
  intro w hw
  have h := hv.conforming w hw
  rw [form_symm, form_sub_left hu.member (hv.conforming _ hv.member) h,
    (hu.weak _ h).2, (hv.weak _ hw).2, sub_self]

-- claim: N15-result-5@1
/-- Lemma 5.1 with both the squared identity and the original square root.
The same argument also gives integrability and nonnegativity of the load
pairing with the error. -/
theorem energyError (hs : s ∈ Ioo (0:ℝ) 1) (hu : Exact Ω s f u)
    (hv : Discrete Ω s f v W) :
    let load := ∫ x in Ω, f x * (u x - v x)
    IntegrableOn (fun x => f x * (u x - v x)) Ω volume ∧
    0 ≤ load ∧ energyNorm Ω s (u-v) ^ 2 = load ∧
    energyNorm Ω s (u-v) = Real.sqrt load := by
  have hV := hv.conforming _ hv.member
  have he := hu.member.sub hV
  obtain ⟨hi,hw⟩ := hu.weak _ he
  have identity : form Ω s (u-v) (u-v) = ∫ x in Ω, f x * (u x - v x) := by
    rw [form_sub_left hu.member hV he, orthogonality hu hv _ hv.member, sub_zero]
    exact hw
  exact ⟨hi, (form_nonneg Ω hs _).trans_eq identity, (energy_sq Ω hs _).trans identity,
    congrArg Real.sqrt identity⟩

#print axioms form_global
#print axioms orthogonality
#print axioms energyError

end NonLocalLib.Application.N15.Fractional
