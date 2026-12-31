module

public import NonLocalLib.Kernel.GraphSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness of the limiting form and constrained minima
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Neumann
open Filter Topology Set Module NormedSpace
open NonLocalLib.Kernel.VariationalSpectrum
open scoped RealInnerProductSpace ENNReal Classical

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {Y Z : Type*}
    {G : Form H Z} {F : ℕ → Form H Y} {k : ℕ} {a b : ℝ}

/-- Compactness with both norm and energy bounds. -/
def BoundedLift (F : ℕ → Form H Y) (G : Form H Z) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : ℕ → Y) (C : ℝ),
    (∀ᶠ n in atTop, ‖(F (φ n)).lift (v n)‖ ≤ 2 ∧
      (F (φ n)).cost (v n) ≤ ENNReal.ofReal C) →
    ∃ (u : Z) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun n => (F (φ (ψ n))).lift (v (ψ n))) atTop (𝓝 (G.lift u))

/-- Compactness and lower bound on minimizing sequences in the continuum. -/
def ClosedUnit (G : Form H Z) : Prop :=
  ∀ (z : ℕ → Z) (r : ℕ → ℝ) (c : ℝ),
    (∀ n, ‖G.lift (z n)‖ = 1) → (∀ n, G.cost (z n) ≤ ENNReal.ofReal (r n)) →
    Tendsto r atTop (𝓝 c) →
    ∃ (u : Z) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun n => G.lift (z (ψ n))) atTop (𝓝 (G.lift u)) ∧
      G.cost u ≤ ENNReal.ofReal c

omit [InnerProductSpace ℝ H] in
theorem diagonal (V : Converges F G) (T : BoundedLift F G) : ClosedUnit G := by
  intro z r c hn he ht
  choose w hw hc using fun n => V.recovery (z n)
  let δ : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b := fun n => max (r n) 0 + δ n
  have hb : Tendsto b atTop (𝓝 (max c 0)) := by
    simpa only [b,add_zero] using (ht.max (tendsto_const_nhds (x:=(0:ℝ)))).add hd
  have pick (n : ℕ) : ∀ᶠ i in atTop,
      dist ((F i).lift (w n i)) (G.lift (z n)) < δ n ∧
      (F i).cost (w n i) < ENNReal.ofReal (b n) := by
    have hp : 0 < δ n := by unfold δ; positivity
    refine (Metric.tendsto_nhds.mp (hw n) _ hp).and
      (eventually_lt_of_limsup_lt ((hc n).trans_lt ((he n).trans_lt ?_)))
    apply (ENNReal.ofReal_lt_ofReal_iff (show 0 < b n by unfold b; positivity)).mpr
    exact (le_max_left _ _).trans_lt (lt_add_of_pos_right _ hp)
  obtain ⟨φ,hφ,hp⟩ := extraction_forall_of_eventually pick
  let v n := w n (φ n)
  have hx : Tendsto (fun n => dist ((F (φ n)).lift (v n)) (G.lift (z n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => dist_nonneg) (fun n => (hp n).1.le)
  obtain ⟨u,ψ,hψ,hu⟩ := T φ hφ v (max c 0 + 1) (by
    filter_upwards [hx.eventually (gt_mem_nhds zero_lt_one),
      hb.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))] with n h1 h2
    have hl := norm_sub_norm_le ((F (φ n)).lift (v n)) (G.lift (z n))
    rw [hn] at hl
    rw [dist_eq_norm] at h1
    exact ⟨by linarith, (hp n).2.le.trans (ENNReal.ofReal_le_ofReal h2.le)⟩)
  refine ⟨u,ψ,hψ,hu.congr_dist (hx.comp hψ.tendsto_atTop),?_⟩
  have h₁ := V.lower _ (hφ.comp hψ) (v ∘ ψ) u hu
  have h₂ := ENNReal.tendsto_ofReal (hb.comp hψ.tendsto_atTop)
  have h₃ : ENNReal.ofReal (max c 0) = ENNReal.ofReal c := by simp
  exact h₁.trans ((liminf_le_liminf (u:=fun n => ENNReal.ofReal (b (ψ n)))
    (Eventually.of_forall fun n => (hp (ψ n)).2.le)).trans_eq (h₂.liminf_eq.trans h₃))

open MeasureTheory NonLocalLib.Kernel.RadialGraph
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {A : ℕ → (X → ℝ) → ℝ} {U : (X → ℝ) → ℝ≥0∞}
    {S : Sampling μ ν ε}

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem sample_unit (L : SampleLimit 2 S A U) (J : SampleCompact 2 S A) :
    ClosedUnit (limitForm μ U) := by
  apply diagonal (L.spectrum J)
  intro φ hφ v C hC
  obtain ⟨ψ,u,hψ,hu,ht⟩ := J φ hφ v
    (fun n => by simpa using S.finite_mem (φ n) (v n)) (max 4 C) (by
      filter_upwards [hC] with n hn
      constructor
      · rw [← graph_norm S A]
        exact (show ‖(graphForm S A (φ n)).lift (v n)‖ ^ 2 ≤ 4 by
          nlinarith [norm_nonneg ((graphForm S A (φ n)).lift (v n)),hn.1]).trans
            (le_max_left _ _)
      · apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ max 4 C by positivity)).mp
        exact hn.2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have hu' : MemLp u 2 μ := by simpa using hu
  exact ⟨⟨u,hu'⟩,ψ,hψ,(lift_iff (fun n =>
    (S.finite_mem (φ (ψ n)) (v (ψ n))).comp_measurePreserving (S.push _)) hu').mpr ht⟩

#print axioms diagonal
#print axioms sample_unit

end NonLocalLib.Application.G6.Neumann

namespace NonLocalLib.Application.G6.Neumann
open Filter Topology Set Module NormedSpace
open NonLocalLib.Kernel.VariationalSpectrum
open scoped RealInnerProductSpace ENNReal Classical

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {Y Z : Type*}
    {G : Form H Z} {F : ℕ → Form H Y} {k : ℕ} {a b : ℝ}

/-- The graph of the weighted weak gradient, with the first coordinate
in a fixed L² space and the second in a vector-valued L² space. -/
structure Realization (G : Form H Z) (W : Submodule ℝ (H × K)) : Prop where
  onto : ∀ x : H, ∃ z, G.lift z = x
  evaluate : ∀ z v, (G.lift z,v) ∈ W → G.cost z = ENNReal.ofReal (‖v‖^2)
  finite : ∀ z, G.cost z ≠ ⊤ → ∃ v, (G.lift z,v) ∈ W

variable {W : Submodule ℝ (H × K)} {x y : H} {v w : K}

/-- Weak equation, including the natural boundary condition. -/
def Equation (W : Submodule ℝ (H × K)) (a : ℝ) (x : H) (v : K) : Prop :=
  (x,v) ∈ W ∧ ∀ y w, (y,w) ∈ W → ⟪v,w⟫ = a * ⟪x,y⟫

theorem paired_add (hp : (x,v) ∈ W) (hq : (y,w) ∈ W) :
    (x+y,v+w) ∈ W := W.add_mem hp hq

theorem paired_sub (hp : (x,v) ∈ W) (hq : (y,w) ∈ W) :
    (x-y,v-w) ∈ W := W.sub_mem hp hq

theorem paired_smul (hp : (x,v) ∈ W) (t : ℝ) :
    (t • x,t • v) ∈ W := W.smul_mem t hp

theorem Realization.unique (R : Realization G W) (hu : (x,v) ∈ W) (hu' : (x,w) ∈ W) :
    v = w := by
  obtain ⟨z,hz⟩ := R.onto 0
  have h := paired_sub hu hu'
  rw [sub_self,← hz] at h
  have h0 := R.evaluate z 0 (by rw [hz];exact W.zero_mem)
  have he := (R.evaluate z _ h).symm.trans h0
  simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,
    ENNReal.ofReal_eq_zero, sq_nonpos_iff, norm_eq_zero, sub_eq_zero] using he

theorem force_linear {m b : ℝ} (h : ∀ t : ℝ, m*t ≤ b) : m = 0 := by
  by_contra hm
  have ht := h ((b+1)/m)
  rw [mul_div_cancel₀ _ hm] at ht
  linarith

theorem mixed (hx : ‖v‖^2 = a * ‖x‖^2)
    (h : ∀ t : ℝ, a * ‖y + t • x‖^2 ≤ ‖w + t • v‖^2) :
    ⟪v,w⟫ = a * ⟪x,y⟫ := by
  have hh : 2 * (a*⟪x,y⟫ - ⟪v,w⟫) = 0 := by
    apply force_linear (b:=‖w‖^2 - a * ‖y‖^2)
    intro t
    have ht := h t
    simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,hx,real_inner_comm x y,real_inner_comm v w] at ht
    linarith
  linarith

theorem equation_of_mode (R : Realization G W) {u : Z} (hu : Mode G a u) (ha : 0 ≤ a) :
    ∃ v, Equation W a (G.lift u) v := by
  obtain ⟨v,hv⟩ := R.finite u (hu.value ▸ ENNReal.ofReal_ne_top)
  have hh : ‖v‖^2 = a := by
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) ha).mp
      ((R.evaluate _ _ hv).symm.trans hu.value)
  refine ⟨v,hv,?_⟩
  intro y w hw
  have hz : 2 * (a*⟪G.lift u,y⟫ - ⟪v,w⟫) = 0 := by
    apply force_linear (b:=‖w‖^2 - a*⟪G.lift u,y⟫^2)
    intro t
    obtain ⟨z,he⟩ := R.onto (y + t • G.lift u)
    have hp := hu.component z
    rw [R.evaluate z (w + t • v) (by rw [he];exact paired_add hw (paired_smul hv t)),he] at hp
    have ht := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hp
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu.unit,
      real_inner_comm (G.lift u) y,norm_add_sq_real,real_inner_smul_right,real_inner_comm v w,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hh] at ht
    linarith
  linarith

theorem Equation.pair (e : Equation W a x v) : ‖v‖^2 = a * ‖x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using e.2 x v e.1

theorem Equation.orthogonal (e : Equation W a x v) (f : Equation W b y w) (hab : a ≠ b) :
    ⟪x,y⟫ = 0 := by
  have h := f.2 _ _ e.1
  rw [real_inner_comm,real_inner_comm x y] at h
  exact (mul_eq_zero.mp (show (a-b) * ⟪x,y⟫ = 0 by
    rw [sub_mul,← e.2 _ _ f.1, h, sub_self])).resolve_left (sub_ne_zero.mpr hab)

#print axioms paired_add
#print axioms paired_sub
#print axioms paired_smul
#print axioms Realization.unique
#print axioms force_linear
#print axioms mixed
#print axioms equation_of_mode
#print axioms Equation.pair
#print axioms Equation.orthogonal

end NonLocalLib.Application.G6.Neumann

namespace NonLocalLib.Application.G6.Neumann
open Filter Topology Set Module NormedSpace
open NonLocalLib.Kernel.VariationalSpectrum
open scoped RealInnerProductSpace ENNReal Classical

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {Y Z : Type*}
    {G : Form H Z} {F : ℕ → Form H Y} {k : ℕ} {a b : ℝ}

variable {W : Submodule ℝ (H × K)} {A : Submodule ℝ H} {x y : H} {v w : K}

def Wide (W : Submodule ℝ (H × K)) : Prop :=
  ∀ A : Submodule ℝ H, FiniteDimensional ℝ A → ∃ x v, (x,v) ∈ W ∧ x ∉ A

def Tight (W : Submodule ℝ (H × K)) : Prop :=
  ∀ (x : ℕ → H) (v : ℕ → K) (a : ℝ), (∀ n, (x n,v n) ∈ W) →
    (∀ n, ‖x n‖ = 1) → Tendsto (fun n => ‖v n‖^2) atTop (𝓝 a) →
    ∃ y w, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 y) ∧
        (y,w) ∈ W ∧ ‖w‖^2 ≤ a

theorem Realization.tight (R : Realization G W) (T : ClosedUnit G) : Tight W := by
  intro u d c hw hn ht
  choose z hz using fun n => R.onto (u n)
  have he (n : ℕ) : G.cost (z n) = ENNReal.ofReal (‖d n‖^2) :=
    R.evaluate _ _ (by rw [hz]; exact hw n)
  obtain ⟨y,ψ,hψ,hu,hy⟩ := T z _ _ (by simpa only [hz] using hn)
    (fun n => (he n).le) ht
  obtain ⟨w,hw⟩ := R.finite _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy)
  rw [R.evaluate _ _ hw] at hy
  exact ⟨G.lift y,w,ψ,hψ,by simpa only [hz,Function.comp_def] using hu,hw,
    (ENNReal.ofReal_le_ofReal_iff (ge_of_tendsto ht
      (Eventually.of_forall fun _ => sq_nonneg _))).mp hy⟩

theorem unit_vector (hw : Wide W) [FiniteDimensional ℝ A]
    (hl : ∀ x ∈ A, ∃ v, (x,v) ∈ W) :
    ∃ x v, (x,v) ∈ W ∧ x ∈ Aᗮ ∧ ‖x‖ = 1 := by
  obtain ⟨y,w,hy,hn⟩ := hw A inferInstance
  have hp : A.starProjection y ∈ A := (A.orthogonalProjectionOnto y).property
  obtain ⟨p,hp'⟩ := hl _ hp
  have he : y - A.starProjection y ≠ 0 :=
    sub_ne_zero.mpr (fun h => hn (h.symm ▸ hp))
  exact ⟨normalize (y-A.starProjection y),_,paired_smul (paired_sub hy hp') _,
    Aᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal y),norm_normalize he⟩

theorem minimum (T : Tight W) (hw : Wide W) [FiniteDimensional ℝ A]
    (hl : ∀ x ∈ A, ∃ v, (x,v) ∈ W) :
    ∃ x v, (x,v) ∈ W ∧ x ∈ Aᗮ ∧ ‖x‖ = 1 ∧
      ∀ y w, (y,w) ∈ W → y ∈ Aᗮ → ‖v‖^2 * ‖y‖^2 ≤ ‖w‖^2 := by
  let S : Set ℝ := {r | ∃ x v, (x,v) ∈ W ∧ x ∈ Aᗮ ∧ ‖x‖ = 1 ∧ ‖v‖^2 = r}
  obtain ⟨x,v,hx,hA,hn⟩ := unit_vector hw hl
  have hS : S.Nonempty := ⟨_,x,v,hx,hA,hn,rfl⟩
  have h0 : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,v,_,_,_,rfl⟩
    exact sq_nonneg _
  obtain ⟨r,_,hr,hm⟩ := exists_seq_tendsto_sInf hS h0
  choose u d hu ha he hd using hm
  have ht : Tendsto (fun n => ‖d n‖^2) atTop (𝓝 (sInf S)) :=
    hr.congr (fun n => (hd n).symm)
  obtain ⟨z,e,φ,hφ,hz,hw',hb⟩ := T u d _ hu he ht
  refine ⟨z,e,hw',A.isClosed_orthogonal.mem_of_tendsto hz
    (Eventually.of_forall fun i => ha (φ i)),
    unit_limit hz (Eventually.of_forall fun i => he (φ i)),?_⟩
  intro y w hW hy
  by_cases h : y = 0
  · simp [h]
  have hz' : ‖y‖⁻¹ • y ∈ Aᗮ := Aᗮ.smul_mem _ hy
  have hi := hb.trans (csInf_le h0 (show ‖‖y‖⁻¹ • w‖^2 ∈ S from
    ⟨_,_,paired_smul hW _,hz',norm_normalize h,rfl⟩))
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖y‖⁻¹),mul_pow,inv_pow,
    ← div_eq_inv_mul] at hi
  exact (le_div_iff₀ (by positivity)).mp hi

#print axioms Realization.tight
#print axioms unit_vector
#print axioms minimum

end NonLocalLib.Application.G6.Neumann
