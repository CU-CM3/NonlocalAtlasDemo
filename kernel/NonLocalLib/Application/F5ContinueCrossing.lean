module

public import NonLocalLib.Application.F5ContinueDyadic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing a slab in F5

The two-sided density lower bound and the slab bound force the two
open caps to be in opposite phases. The proof uses positive support
of each phase rather than a topological representative. A finite packing
by translates controls the volume of the thin slab.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s α r R d : ℝ} {E : Set (Space n)} {e x : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def strip (e : X) (d : ℝ) := ball (0:X) 1 ∩ {z | |⟪e,z⟫| ≤ d}

theorem strip_meas (e : X) (d : ℝ) : MeasurableSet (strip e d) :=
  measurableSet_ball.inter
    (isClosed_le (show Continuous (fun z : X => |⟪e,z⟫|) by fun_prop) continuous_const).measurableSet

theorem strip_pack {M : ℕ} (hm : 0 < (M:ℝ)) (he : ‖e‖ = 1) (hd : d < 1/(2*M)) :
    M * (vol).real (strip e d) ≤ (vol).real (ball 0 2) := by
  let v := fun i : ℕ => ((i:ℝ)/M) • e
  let A := fun i : ℕ => v i +ᵥ strip e d
  have hA (i : ℕ) (hi : i ∈ Finset.range M) : A i ⊆ ball 0 2 := by
    have hle : (i:ℝ) < M := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
    have hv : ‖v i‖ < 1 := by
      rw [show v i = _ from rfl,norm_smul,he,mul_one,Real.norm_of_nonneg (by positivity)]
      exact (div_lt_one hm).mpr hle
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_ball_zero_iff]
    change ‖v i + z‖ < 2
    linarith [norm_add_le (v i) z,mem_ball_zero_iff.mp hz.1]
  have hmem (i : ℕ) (z : X) (hz : z ∈ A i) : |⟪e,z⟫ - (i:ℝ)/M| ≤ d := by
    obtain ⟨y,hy,rfl⟩ := hz
    change |⟪e,v i + y⟫ - _| ≤ _
    simpa [v,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he] using
      (show |⟪e,y⟫| ≤ d from hy.2)
  have sep (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h₁ := (abs_le.mp (hmem i z hz)).2
    have h₂ := (abs_le.mp (hmem j z hz')).1
    have hj : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    have ha : (i:ℝ)/M + 2*(1/(2*M)) ≤ (j:ℝ)/M := by
      field_simp
      linarith
    linarith
  have hp : (↑(Finset.range M) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact sep i j h
    exact (sep j i h).symm
  have hmeas (i : ℕ) (_ : i ∈ Finset.range M) : MeasurableSet (A i) :=
    (strip_meas e d).const_vadd (v i)
  have hsum := measureReal_biUnion_finset (μ:=vol) hp hmeas
    (fun i hi => ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (hA i hi)))
  have hvol (i : ℕ) : (vol).real (A i) = (vol).real (strip e d) := by
    unfold A
    rw [measureReal_def,measureReal_def,measure_vadd]
  have hle := measureReal_mono (μ:=vol)
    (show (⋃ i ∈ Finset.range M, A i) ⊆ ball 0 2 from iUnion₂_subset hA) measure_ball_lt_top.ne
  rw [hsum] at hle
  simpa only [hvol,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hle

theorem strip_small {c : ℝ} (hc : 0 < c) :
    ∃ δ > (0:ℝ), ∀ e : Space n, ‖e‖ = 1 → ∀ d < δ, (vol).real (strip e d) < c := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((vol).real (ball 0 2)/c)
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (div_nonneg ENNReal.toReal_nonneg hc.le) hM
  refine ⟨1/(2*M),by positivity,?_⟩
  intro e he d hd
  exact (mul_lt_mul_iff_right₀ hm).mp ((strip_pack hm he hd).trans_lt ((div_lt_iff₀ hc).mp hM))

def phase (E : Set X) := ((vol).restrict E).support

theorem phases_cover (he : MeasurableSet E) : phase E ∪ phase Eᶜ = univ := by
  rw [phase,phase,← Measure.support_add,Measure.restrict_add_restrict_compl he,
    Measure.support_eq_univ]

theorem phase_edge (E : Set X) : phase E ∩ phase Eᶜ ⊆ edge E := by
  intro x hx r hr
  have hp (A : Set X) (h : x ∈ phase A) : 0 < vol (A ∩ ball x r) := by
    have hi := (Measure.mem_support_iff_forall x).mp h _ (ball_mem_nhds x hr)
    rwa [Measure.restrict_apply measurableSet_ball,inter_comm] at hi
  exact ⟨hp _ hx.1,hp _ hx.2⟩

theorem outside_strip (he : MeasurableSet E)
    (h : (vol).real (strip e d) < (vol).real (E ∩ ball 0 1)) :
    ∃ z ∈ phase E, z ∈ ball (0:X) 1 ∧ d < |⟪e,z⟫| := by
  have hphase : ∀ᵐ z ∂vol, z ∈ E → z ∈ phase E :=
    (ae_restrict_iff' he).mp Measure.support_mem_ae
  by_contra! ha
  apply h.not_ge
  apply ENNReal.toReal_mono
    (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (show strip e d ⊆ ball 0 1 from inter_subset_left)))
  apply measure_mono_ae
  filter_upwards [hphase] with z hz
  intro hm
  exact ⟨hm.2,ha z (hz hm.1) hm.2⟩

theorem crosses {S : Set X} (he : MeasurableSet E) (hs : IsPreconnected S)
    (h₁ : (S ∩ phase E).Nonempty) (h₂ : (S ∩ phase Eᶜ).Nonempty) :
    (S ∩ edge E).Nonempty := by
  have hcov : S ⊆ phase E ∪ phase Eᶜ := by rw [phases_cover he]; exact subset_univ _
  obtain ⟨x,hx,h⟩ := isPreconnected_closed_iff.mp hs _ _ Measure.isClosed_support
    Measure.isClosed_support hcov h₁ h₂
  exact ⟨x,hx,phase_edge E h⟩

def upper (e : X) (R d : ℝ) := ball (0:X) R ∩ {z | d < ⟪e,z⟫}
def lower (e : X) (R d : ℝ) := ball (0:X) R ∩ {z | ⟪e,z⟫ < -d}

theorem empty_caps (he : MeasurableSet E) (hs : slab E e R d) :
    (∀ x ∈ upper e R d, ∀ y ∈ upper e R d, x ∈ phase E → y ∈ phase Eᶜ → False) ∧
    (∀ x ∈ lower e R d, ∀ y ∈ lower e R d, x ∈ phase E → y ∈ phase Eᶜ → False) := by
  have hl : IsLinearMap ℝ (fun z : X => ⟪e,z⟫) := (innerSL ℝ e).toLinearMap.isLinear
  have hu : Convex ℝ (upper e R d) := (convex_ball _ _).inter (convex_halfSpace_gt hl _)
  have hb : Convex ℝ (lower e R d) := (convex_ball _ _).inter (convex_halfSpace_lt hl _)
  constructor
  · intro x hx y hy hp hq
    obtain ⟨z,hz,h₁⟩ := crosses he hu.isPreconnected ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
    exact (abs_le.mp (hs.2 z h₁ (mem_ball_zero_iff.mp hz.1))).2.not_gt hz.2
  intro x hx y hy hp hq
  obtain ⟨z,hz,h₁⟩ := crosses he hb.isPreconnected ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  exact (abs_le.mp (hs.2 z h₁ (mem_ball_zero_iff.mp hz.1))).1.not_gt hz.2

def CrossesCaps (E : Set X) (e : X) (R d : ℝ) :=
  ∀ S : Set X, IsPreconnected S → (S ∩ upper e R d).Nonempty →
    (S ∩ lower e R d).Nonempty → (S ∩ edge E).Nonempty

theorem caps_separate (he : MeasurableSet E) (hr : 1 ≤ R) (hs : slab E e R d)
    (h₁ : (vol).real (strip e d) < (vol).real (E ∩ ball 0 1))
    (h₂ : (vol).real (strip e d) < (vol).real (Eᶜ ∩ ball 0 1)) :
    CrossesCaps E e R d := by
  have reps (A : Set X) (ha : MeasurableSet A)
      (h : (vol).real (strip e d) < (vol).real (A ∩ ball 0 1)) :
      ∃ z ∈ phase A, z ∈ upper e R d ∨ z ∈ lower e R d := by
    obtain ⟨z,hz,hz',hz''⟩ := outside_strip ha h
    refine ⟨z,hz,?_⟩
    have hR := ball_subset_ball hr hz'
    rcases le_total 0 ⟪e,z⟫ with ha|ha
    · rw [abs_of_nonneg ha] at hz''
      exact .inl ⟨hR,hz''⟩
    rw [abs_of_nonpos ha] at hz''
    exact .inr ⟨hR,by change ⟪e,z⟫ < -d; linarith⟩
  obtain ⟨p,hp,hp'⟩ := reps E he h₁
  obtain ⟨q,hq,hq'⟩ := reps Eᶜ he.compl h₂
  intro S hc hu hl
  obtain ⟨x,hx,hx'⟩ := hu
  obtain ⟨y,hy,hy'⟩ := hl
  obtain ⟨hh,hh'⟩ := empty_caps he hs
  have both (z : X) : z ∈ phase E ∨ z ∈ phase Eᶜ := by
    rw [← mem_union,phases_cover he]; exact mem_univ _
  refine crosses he hc ?_ ?_
  · rcases hp' with hp'|hp'
    · exact ⟨x,hx,(both x).resolve_right (hh p hp' x hx' hp)⟩
    exact ⟨y,hy,(both y).resolve_right (hh' p hp' y hy' hp)⟩
  rcases hq' with hq'|hq'
  · exact ⟨x,hx,(both x).resolve_left (fun h => hh x hx' q hq' h hq)⟩
  exact ⟨y,hy,(both y).resolve_left (fun h => hh' y hy' q hq' h hq)⟩

variable [NeZero n]

theorem cross_threshold (hs : 0 < s) (hs' : s < 1) :
    ∃ δ > (0:ℝ), ∀ B E : Set X, MeasurableSet E → MeasurableSet B →
      Minimal s B E → ball (0:X) 1 ⊆ B → (0:X) ∈ edge E →
      ∀ e R d, 1 ≤ R → d < δ → slab E e R d → CrossesCaps E e R d := by
  obtain ⟨c,hc,hd⟩ := density n hs hs'
  obtain ⟨δ,hδ,hsmall⟩ := strip_small (n:=n) hc
  refine ⟨δ,hδ,?_⟩
  intro B E he hb hm hi h₀ e R d hr hw hsl
  have hden := (hd B E he 0 h₀ 1 zero_lt_one).2 hb hm
  have h₁ := hden.1 (inter_subset_right.trans hi)
  have h₂ := hden.2 (inter_subset_right.trans hi)
  rw [one_pow,mul_one] at h₁ h₂
  have h := hsmall e hsl.1 d hw
  exact caps_separate he hr hsl (h.trans_le h₁) (h.trans_le h₂)

theorem cross_eventually {A : ℕ → Set X} {k : ℕ → ℕ}
    (hs : 0 < s) (hs' : s < 1) (hm : ∀ j, Rescaled (A j) s α (k j))
    {D : ℕ → ℝ} (hd : Tendsto D atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ e R, 1 ≤ R → slab (A j) e R (D j) → CrossesCaps (A j) e R (D j) := by
  obtain ⟨δ,hδ,h⟩ := cross_threshold (n:=n) hs hs'
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with j hj
  intro e R hr hsl
  have hb : ball (0:X) 1 ⊆ ball 0 ((2:ℝ)^k j) := ball_subset_ball
    (one_le_pow₀ (by norm_num))
  exact h _ _ (hm j).measurable measurableSet_ball (hm j).min hb (hm j).atZero
    e R _ hr hj hsl

#print axioms cross_threshold

end NonLocalLib.Application.F5.Blowup
