module

public import NonLocalLib.Application.H5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# Two-time renewal operators

H5, Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1708–1710.
See the cited journal edition in editions.json.

Unlike the homogeneous Section 4 special case, a restart here takes an
absolute start time and an absolute terminal time. The kernel is sampled
at the beginning of the waiting interval, not at the observation time.
The calculations below concern transition operators. The conditional
identities on the original filtrations require separate stochastic proofs.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5RoundTwo
open NonLocalLib.Application.H5 MeasureTheory Set
open scoped ENNReal

variable {X : Type*} {q s t v : ℝ}

abbrev Restart (X : Type*) := ℝ → ℝ → Payoff X → X → ℝ

/-- Equation (3.1) with the residual clock. At exactly the restart
time the value comes from the initial law of the restarted process. -/
def residual (A : Restart X) (s t : ℝ) (f : Payoff X) (x : X) (r : ℝ) : ℝ :=
  if t - s < r then f x (r - (t - s)) else A (s+r) t f x

-- claim: H5-t3-1@1
/-- Theorem 3.1(i), equation (3.1). Extend composition and preservation
of one from restarts with zero residual to all nonnegative residuals,
allowing time-dependent kernels. The restart identities, optional-time
Markov property and quasi-left-continuity are not proved here. -/
theorem residual_laws (A : Restart X) (f : Payoff X) (_hqs : q ≤ s) (hst : s ≤ t)
    (hone : ∀ a ≤ t, ∀ y, A a t (fun _ _ => 1) y = 1)
    (hz : ∀ a ≤ s, ∀ y, A a s (residual A s t f) y = A a t f y)
    (x : X) (r : ℝ) (_hr : 0 ≤ r) :
    residual A q t (fun _ _ => 1) x r = 1 ∧
    residual A q s (residual A s t f) x r = residual A q t f x r := by
  constructor
  · rw [residual]
    split
    · rfl
    · exact hone _ (by linarith) _
  · by_cases h : s - q < r
    · rw [residual, ite_eq_left h]
      by_cases k : t - q < r
      · rw [residual, ite_eq_left (show t - s < r - (s - q) by linarith),
          residual, ite_eq_left k, show r - (s - q) - (t - s) = r - (t - q) by linarith]
      · rw [residual, ite_eq_right (show ¬ t - s < r - (s - q) by linarith),
          residual, ite_eq_right k, show s + (r - (s - q)) = q + r by linarith]
    · rw [residual, ite_eq_right h, hz _ (by linarith),
        residual, ite_eq_right (show ¬ t - q < r by linarith)]

#print axioms residual_laws

variable [MeasurableSpace X] [Add X]

abbrev Law (X : Type*) [MeasurableSpace X] := X → ℝ → Measure (X × ℝ)

/-- The remaining horizon identifies the absolute time of a renewal. -/
def endpoint (O : Restart X) (t : ℝ) : Origin X :=
  fun r => O (t-r) t

/-- Equations (3.2)–(3.3), including the printed zero-measure convention.
The `lagging_formula` identity splits this integral into the two branches. -/
def age (K : Law X) (O : Restart X) (s t : ℝ) (f : Payoff X) (x : X) (v : ℝ) : ℝ :=
  lagging (fun y => K y (s-v)) (endpoint O t) (t-s) f x v

variable {K : Law X} {O : Restart X} {x : X}

-- claim: H5-t3-2@1
/-- Theorem 3.2(i), constant test in (3.2)–(3.3). For a nonnegative
age and finite positive-age tails, the printed transition preserves one
exactly at age zero or when the conditioning tail has positive mass.
Assume that restarts preserve one. This identifies the support restriction
without claiming that off-support states are attained on sample paths. -/
theorem age_preserves_one_iff (hst : s ≤ t) (hv : 0 ≤ v)
    (hk : 0 < v → K x (s-v) (tail v) ≠ ∞)
    (ho : ∀ a ≤ t, ∀ y, O a t (fun _ _ => 1) y = 1) :
    age K O s t (fun _ _ => 1) x v = 1 ↔ v = 0 ∨ 0 < K x (s-v) (tail v) := by
  constructor
  · intro h
    by_cases h0 : v = 0
    · exact Or.inl h0
    right
    by_contra! hnull
    have hzero : K x (s-v) (tail v) = 0 := nonpos_iff_eq_zero.mp hnull
    simp [age, lagging, h0, measureReal_def, hzero] at h
  · intro h
    refine supported_preserves_one (sub_nonneg.mpr hst) hv ?_ ?_
    · intro hpos
      exact fun hzero => (h.resolve_left hpos.ne').ne' ((measureReal_eq_zero_iff (hk hpos)).mp hzero)
    · intro u hu y
      exact ho _ (sub_le_self t hu) y

#print axioms age_preserves_one_iff

-- claim: H5-t3-2@1
/-- Theorem 3.2(i), composition for the two-time age operator (3.3).
Assume the age-zero composition law, finite positive-age tails, and
integrability of the terminal reward. Retain atoms at the intermediate
threshold in the survival branch, including the zero-tail convention.
This does not prove the pathwise conditional-expectation identity. -/
theorem age_compose (f : Payoff X) (hqs : q ≤ s) (hst : s ≤ t) (hv : 0 ≤ v)
    (hk : ∀ a > 0, K x (q-v) (tail a) ≠ ∞)
    (hi : 0 < v → IntegrableOn (reward (endpoint O t) f x (v+(t-q))) (tail v) (K x (q-v)))
    (hz : ∀ a ≤ s, ∀ y, O a s (age K O s t f) y = O a t f y) :
    age K O q s (age K O s t f) x v = age K O q t f x v := by
  rcases hv.eq_or_lt with h | h
  · rw [← h, age, lagging, ite_eq_left rfl, age, lagging, ite_eq_left rfl]
    simp only [endpoint, sub_sub_cancel]
    exact hz q hqs x
  specialize hi h
  let a := v + (s-q)
  let b := v + (t-q)
  let m := K x (q-v)
  have ha : 0 < a := add_pos_of_pos_of_nonneg h (sub_nonneg.mpr hqs)
  have hbase : s - a = q - v := by unfold a; linarith
  have htop : a + (t-s) = b := by unfold a b; linarith
  let early : Set (X × ℝ) := tail v \ tail a
  have hsub : (tail a : Set (X × ℝ)) ⊆ tail v :=
    fun _ hw => (le_add_of_nonneg_right (sub_nonneg.mpr hqs)).trans hw
  have hm : MeasurableSet early := (tail_measurable v).diff (tail_measurable a)
  have he : EqOn (reward (endpoint O s) (age K O s t f) x a)
      (reward (endpoint O t) f x b) early := by
    intro w hw
    have hw' : w.2 < a := lt_of_not_ge hw.2
    have hwb : w.2 < b := by linarith
    rw [reward, ite_eq_left hw', reward, ite_eq_left hwb]
    unfold endpoint
    rw [hz _ (by linarith), show s - (a - w.2) = t - (b - w.2) by linarith]
  have hl : EqOn (reward (endpoint O s) (age K O s t f) x a)
      (fun _ => age K O s t f x a) (tail a) := fun _ hw => ite_eq_right (not_lt.mpr hw)
  have hear := (hi.mono_set (show early ⊆ tail v from sdiff_subset)).congr_fun he.symm hm
  have hlate := (integrableOn_const (C := age K O s t f x a) (hk a ha)).congr_fun
    hl.symm (tail_measurable a)
  have hsplit := setIntegral_union (show Disjoint early (tail a) from disjoint_sdiff_left)
    (tail_measurable _) hear hlate
  have mass : m.real (tail a) * age K O s t f x a =
      ∫ w in tail a, reward (endpoint O t) f x b w ∂m := by
    rw [age, hbase, ← htop]
    exact mass_mul_lagging (K := fun y => K y (q-v)) ha (hk _ ha)
  rw [show early ∪ tail a = tail v from sdiff_union_of_subset hsub, setIntegral_congr_fun hm he,
    setIntegral_congr_fun (tail_measurable _) hl, setIntegral_const, smul_eq_mul, mass] at hsplit
  unfold early at hsplit
  rw [setIntegral_sdiff (tail_measurable _) hi hsub, sub_add_cancel] at hsplit
  conv_rhs => rw [age, lagging, ite_eq_right h.ne']
  conv_lhs => rw [age, lagging, ite_eq_right h.ne']
  exact congrArg (fun z : ℝ => z / m.real (tail v)) hsplit

#print axioms age_compose

/-- Transform the pre-jump position and time, together with the jump
increment, into the two positions, the age and the residual time. -/
def crossing (t : ℝ) (z : (X × ℝ) × (X × ℝ)) : X × X × ℝ × ℝ :=
  (z.1.1, z.1.1 + z.2.1, t - z.1.2, z.2.2 - (t - z.1.2))

-- claim: H5-t2-3@1
/-- Theorem 2.3, positive elapsed time. Push the separate continuous
and jump crossing laws through the position and clock maps, obtaining
the joint test-function integral with the weak lower tail threshold.
The occupation and compensation laws themselves are inputs, as are
the path identifications on the two events. The initial atom is separate. -/
theorem joint_test [MeasurableAdd₂ X] {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℝ} (_ht : τ < t) (P : Measure Ω) (C : Set Ω) (hc : MeasurableSet C)
    (state : Ω → X × X × ℝ × ℝ) (pos : Ω → X)
    (jump : Ω → (X × ℝ) × (X × ℝ))
    (hd : ∀ ω ∈ C, state ω = (pos ω, pos ω, 0, 0))
    (hj : ∀ ω ∈ Cᶜ, state ω = crossing t (jump ω))
    (dx : Measure X) (d : X → ℝ) (U : Measure (X × ℝ)) (J : Law X)
    (f : X × X × ℝ × ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω => f (state ω)) P)
    (B : ℝ) (hb : ∀ z, |f z| ≤ B)
    (hcont : ∀ g : X → ℝ, Measurable g → (∀ z, |g z| ≤ B) →
      (∫ ω in C, g (pos ω) ∂P) = ∫ x, g x * d x ∂dx)
    (hjump : ∀ g : (X × ℝ) × (X × ℝ) → ℝ, Measurable g → (∀ z, |g z| ≤ B) →
      (∫ ω in Cᶜ, g (jump ω) ∂P) =
        ∫ p in {z : X × ℝ | z.2 ∈ Icc τ t},
          ∫ w in tail (t-p.2), g (p,w) ∂J p.1 p.2 ∂U) :
    (∫ ω, f (state ω) ∂P) = (∫ x, f (x,x,0,0) * d x ∂dx) +
      ∫ p in {z : X × ℝ | z.2 ∈ Icc τ t},
        ∫ w in tail (t-p.2), f (p.1,p.1+w.1,t-p.2,w.2-(t-p.2)) ∂J p.1 p.2 ∂U := by
  have hdiag : Measurable (fun x : X => f (x,x,0,0)) := by
    apply hf.comp (f := fun x => (x,x,0,0))
    measurability
  have hcross : Measurable (fun z => f (crossing t z)) := by
    apply hf.comp (f := crossing t)
    unfold crossing
    measurability
  rw [← integral_add_compl hc hi]
  congr 1
  · refine Eq.trans ?_ (hcont _ hdiag (fun _ => hb _))
    exact setIntegral_congr_fun hc (fun ω h => congrArg f (hd ω h))
  · refine Eq.trans ?_ (hjump _ hcross (fun _ => hb _))
    exact setIntegral_congr_fun hc.compl (fun ω h => congrArg f (hj ω h))

#print axioms joint_test

end NonLocalLib.Application.H5RoundTwo
