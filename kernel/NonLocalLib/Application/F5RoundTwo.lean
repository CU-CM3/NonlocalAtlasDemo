module

public import NonLocalLib.Application.F5
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F5

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {B E : Set (Space n)} {A : ℕ → Set (Space n)}

/-- Count each oriented interaction from E to its complement touching B. -/
def pairs (s : ℝ) (B E : Set (Space n)) (p : Space n × Space n) : ℝ≥0∞ :=
  {q : Space n × Space n | q.1 ∈ E ∧ q.2 ∉ E ∧ (q.1 ∈ B ∨ q.2 ∈ B)}.indicator
    (fun q => ENNReal.ofReal (‖q.1 - q.2‖ ^ (-(n : ℝ) - s))) p

def perimeter (s : ℝ) (B E : Set (Space n)) : ℝ≥0∞ :=
  ∫⁻ p, pairs s B E p ∂(volume.prod volume)

theorem pairMeasurable (s : ℝ) (hb : MeasurableSet B) (he : MeasurableSet E) :
    Measurable (pairs s B E) := by
  apply Measurable.indicator
  · fun_prop
  · exact (he.preimage measurable_fst).inter ((he.compl.preimage measurable_snd).inter
      ((hb.preimage measurable_fst).union (hb.preimage measurable_snd)))

/-- Almost-everywhere convergence of indicators in set notation. -/
def setLimit (A : ℕ → Set (Space n)) (E : Set (Space n)) : Prop :=
  ∀ᵐ x ∂volume, ∀ᶠ k in atTop, x ∈ A k ↔ x ∈ E

theorem pairLimit (s : ℝ) (B : Set (Space n)) (h : setLimit A E) :
    ∀ᵐ p ∂(volume.prod volume), Tendsto (fun k => pairs s B (A k) p) atTop
      (𝓝 (pairs s B E p)) := by
  have h₁ : ∀ᵐ p : Space n × Space n ∂(volume.prod volume), ∀ᶠ k in atTop, p.1 ∈ A k ↔ p.1 ∈ E :=
    Measure.quasiMeasurePreserving_fst.ae h
  have h₂ : ∀ᵐ p : Space n × Space n ∂(volume.prod volume), ∀ᶠ k in atTop, p.2 ∈ A k ↔ p.2 ∈ E :=
    Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h₁, h₂] with p hx hy
  apply tendsto_const_nhds.congr'
  filter_upwards [hx, hy] with k hu hv
  classical
  simp [pairs, indicator, hu, hv]

theorem perimeterLiminf (s : ℝ) (hb : MeasurableSet B)
    (ha : ∀ k, MeasurableSet (A k)) (h : setLimit A E) :
    perimeter s B E ≤ liminf (fun k => perimeter s B (A k)) atTop := by
  refine le_trans ?_ (lintegral_liminf_le (fun k => pairMeasurable s hb (ha k)))
  apply lintegral_mono_ae
  filter_upwards [pairLimit s B h] with p hp
  exact hp.liminf_eq.ge

def admissible (B E : Set (Space n)) : Set (Set (Space n)) :=
  {F | MeasurableSet F ∧ ∀ x ∉ B, x ∈ F ↔ x ∈ E}

-- claim: F5-t3-2@1
/-- Theorem 3.2, direct minimization with fixed exterior values. Work with
the oriented singular-kernel energy, choose a minimizing sequence, prove
the pairwise Fatou bound and obtain a minimizer. Finiteness of an initial
competitor and subsequence compactness on its sublevel are input data. -/
theorem existsMinimizer (s : ℝ) (hb : MeasurableSet B) (he : MeasurableSet E)
    (hfin : perimeter s B E ≠ ⊤)
    (hcompact : ∀ A : ℕ → Set (Space n), (∀ k, A k ∈ admissible B E) →
      (∀ k, perimeter s B (A k) ≤ perimeter s B E) →
      ∃ F ∈ admissible B E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ setLimit (A ∘ σ) F) :
    ∃ F ∈ admissible B E, perimeter s B F ≠ ⊤ ∧ IsMinOn (perimeter s B) (admissible B E) F := by
  let K := {F ∈ admissible B E | perimeter s B F ≤ perimeter s B E}
  have hE : E ∈ K := ⟨⟨he, fun _ _ => Iff.rfl⟩, le_rfl⟩
  let S := perimeter s B '' K
  obtain ⟨u, _, hu, hs⟩ := exists_seq_tendsto_sInf (show S.Nonempty from ⟨_, E, hE, rfl⟩)
    (OrderBot.bddBelow _)
  choose A ha heq using hs
  obtain ⟨F,hF,σ,hσ,hlim⟩ := hcompact A (fun k => (ha k).1) (fun k => (ha k).2)
  have hlow := perimeterLiminf s hb (fun k => (ha (σ k)).1.1) hlim
  have hseq : Tendsto (fun k => perimeter s B (A (σ k))) atTop (𝓝 (sInf S)) := by
    simpa only [Function.comp_def, heq] using hu.comp hσ.tendsto_atTop
  rw [hseq.liminf_eq] at hlow
  have hle := hlow.trans (sInf_le (show perimeter s B E ∈ S from ⟨E,hE,rfl⟩))
  refine ⟨F,hF,ne_top_of_le_ne_top hfin hle, ?_⟩
  intro G hG
  rcases le_total (perimeter s B G) (perimeter s B E) with hl | hr
  · exact hlow.trans (sInf_le ⟨G,⟨hG,hl⟩,rfl⟩)
  · exact hle.trans hr

#print axioms existsMinimizer

def splice (B F E : Set (Space n)) := (F ∩ B) ∪ (E \ B)

/-- Cross-boundary dominator, independent of the exterior data. -/
def cross (s : ℝ) (B : Set (Space n)) := pairs s B B + pairs s B Bᶜ

theorem spliceBound (s : ℝ) (B F E : Set (Space n)) (p : Space n × Space n) :
    pairs s B (splice B F E) p ≤ pairs s B F p + cross s B p := by
  classical
  by_cases hx : p.1 ∈ B <;> by_cases hy : p.2 ∈ B <;>
    simp [pairs, splice, cross, indicator, hx, hy] <;> split_ifs <;> simp_all

-- claim: F5-t3-3@1
/-- Theorem 3.3 with almost-everywhere convergence of indicators. Replace
the exterior of every limit competitor by each moving exterior. Prove
convergence of these energies by domination, then minimality and convergence
of the minima. The finite cross interaction and passage from local L¹ to
almost-everywhere convergent subsequences are separate. -/
theorem limitMinimizer (s : ℝ) (hb : MeasurableSet B) (he : MeasurableSet E)
    (ha : ∀ k, MeasurableSet (A k)) (h : setLimit A E)
    (hfin : (∫⁻ p, cross s B p ∂(volume.prod volume)) ≠ ⊤)
    (hmin : ∀ k, IsMinOn (perimeter s B) (admissible B (A k)) (A k)) :
    IsMinOn (perimeter s B) (admissible B E) E ∧
      Tendsto (fun k => perimeter s B (A k)) atTop (𝓝 (perimeter s B E)) := by
  have low := perimeterLiminf s hb ha h
  have upper (F : Set (Space n)) (hf : F ∈ admissible B E) :
      limsup (fun k => perimeter s B (A k)) atTop ≤ perimeter s B F := by
    by_cases htop : perimeter s B F = ⊤
    · exact htop ▸ le_top
    let G := fun k => splice B F (A k)
    have hg (k : ℕ) : G k ∈ admissible B (A k) := by
      refine ⟨(hf.1.inter hb).union ((ha k).diff hb), ?_⟩
      intro x hx
      simp [G, splice, hx]
    have hl : setLimit G F := by
      filter_upwards [h] with x hx
      filter_upwards [hx] with k hk
      by_cases hm : x ∈ B
      · simp [G, splice, hm]
      · simp [G, splice, hm, hk, hf.2 x hm]
    have hd : (∫⁻ p, pairs s B F p + cross s B p ∂(volume.prod volume)) ≠ ⊤ := by
      rw [lintegral_add_left (pairMeasurable s hb hf.1)]
      exact ENNReal.add_ne_top.mpr ⟨htop,hfin⟩
    have hseq : Tendsto (fun k => perimeter s B (G k)) atTop (𝓝 (perimeter s B F)) :=
      tendsto_lintegral_of_dominated_convergence _
        (fun k => pairMeasurable s hb (hg k).1)
        (fun k => ae_of_all _ (spliceBound s B F (A k))) hd (pairLimit s B hl)
    exact (limsup_le_limsup (u := fun k => perimeter s B (A k))
      (v := fun k => perimeter s B (G k)) (Eventually.of_forall fun k => hmin k (hg k))).trans_eq
      hseq.limsup_eq
  constructor
  · intro F hf
    exact low.trans (le_trans liminf_le_limsup (upper F hf))
  · exact tendsto_order.mpr ⟨fun _ hlt => eventually_lt_of_lt_liminf (hlt.trans_le low),
      fun _ hgt => eventually_lt_of_limsup_lt ((upper E ⟨he,fun _ _ => Iff.rfl⟩).trans_lt hgt)⟩

#print axioms limitMinimizer

-- claim: F5-t4-1@1
/-- Theorem 4.1, the De Giorgi iteration after (4.1). For exponent
a = (n−s)/n and the dyadic ball masses v, derive a universal lower bound
on the initial mass from nonvanishing in the half-ball and the stated
nonlinear recurrence. The geometric estimate giving that recurrence
and rescaling to the original ball are separate. -/
theorem dyadicDensity {a C : ℝ} (ha : 0 < a) (ha' : a < 1) (hc : 0 < C) :
    ∃ c > (0 : ℝ), ∀ v : ℕ → ℝ, (∃ m > (0 : ℝ), ∀ k, m ≤ v k) →
      (∀ k, (v (k+1)) ^ a ≤ 2 ^ (k+1) * C * v k) → c ≤ v 0 := by
  have h : 0 < 1 - a := by linarith
  let q := ((1:ℝ)/2) ^ ((1-a)⁻¹)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hpow (x : ℝ) (hx : 0 < x) :
      (x ^ ((1-a)⁻¹)) ^ (1-a) = x := by
    rw [← Real.rpow_mul hx.le, inv_mul_cancel₀ h.ne', Real.rpow_one]
  have hqeq : 2*q = q ^ a := by
    have he : q ^ (1-a) = 1/2 := hpow _ (by norm_num)
    rw [Real.rpow_sub hq, Real.rpow_one, div_eq_iff (by positivity)] at he
    linarith
  let c := (q ^ a / (2*C)) ^ ((1-a)⁻¹)
  have hcp : 0 < c := by unfold c; positivity
  have hceq : 2*C*c = c ^ a * q ^ a := by
    have he : c ^ (1-a) = q ^ a / (2*C) := hpow _ (by positivity)
    rw [Real.rpow_sub hcp, Real.rpow_one, div_eq_div_iff (by positivity) (by positivity)] at he
    linarith
  refine ⟨c,hcp,?_⟩
  rintro v ⟨m,hm,hv⟩ ht
  by_contra! hsmall
  have step (k : ℕ) : v k ≤ c * q ^ k := by
    induction k with
    | zero => simpa using hsmall.le
    | succ k ih =>
      apply (Real.rpow_le_rpow_iff (hm.trans_le (hv _)).le (by positivity) ha).mp
      refine (ht k).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
      rw [Real.mul_rpow hcp.le (by positivity), ← Real.rpow_natCast_mul hq.le,
        mul_comm ((↑(k+1) : ℝ)) a, Real.rpow_mul_natCast hq.le, pow_succ, pow_succ]
      calc
        _ = 2*C*c * (2*q)^k := by rw [mul_pow]; ring
        _ = _ := by rw [hceq, hqeq]; ring
  have hlim : Tendsto (fun k : ℕ => c * q ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul c
  exact hm.not_ge (ge_of_tendsto hlim (Eventually.of_forall fun k => (hv k).trans (step k)))

#print axioms dyadicDensity

-- claim: F5-t5-1@1
/-- Theorem 5.1, radial reflection estimate (5.2) for the change
of variables in the asymmetric part of the interaction. For x and y
in the sphere centered at the origin (coordinates after translation),
reflect y on its ray and prove that the pair distance cannot decrease.
This does not establish the truncation estimate or the full sign result. -/
theorem reflectedDistance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {x y : X} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hy' : y ≠ 0) :
    ‖x - y‖ ≤ ‖x - ((2*R - ‖y‖) / ‖y‖) • y‖ := by
  have hp := norm_pos_iff.mpr hy'
  have h : ⟪x, y⟫ ≤ R * ‖y‖ := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hx hp.le)
  have hq : ‖((2*R - ‖y‖) / ‖y‖) • y‖ = 2*R - ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hp.le),
      div_mul_cancel₀ _ hp.ne']
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_sub_sq_real, hq, real_inner_smul_right]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h)]

#print axioms reflectedDistance

end NonLocalLib.Application.F5
