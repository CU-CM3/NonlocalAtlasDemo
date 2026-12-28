module

public import NonLocalLib.Application.E7FifthMaximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The whole-space comparison before taking limits

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
Equation (3.13) is used in classical form, with pressure derivatives
(4.12) and (4.14). The nonnegativity, mass and supremum bounds
are those of (3.15). Neither an exponential tail at positive times
nor an inequality at a presumed contact point enters these data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

structure Smooth (s c k δ μ L : ℝ) (U : ℝ → E → ℝ) : Prop where
  visc : δ ∈ Icc (0:ℝ) 1
  shift : 0 ≤ μ
  cont : ContinuousOn (fun p : ℝ × E => U p.1 p.2) (Ici 0 ×ˢ univ)
  nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ U t x
  bounded : ∀ t, 0 ≤ t → ∀ x, U t x ≤ L
  space : ∀ t, 0 ≤ t → Integrable (U t)
  mass : ∀ t, 0 ≤ t → (∫ x, U t x) ≤ ∫ x, U 0 x
  eqn : ∀ t, 0 < t → ∀ x, ∃ G J,
    Gradient (U t) x G ∧ Diagonal (U t) x J ∧
    Integrable (pressureTerm s c k μ (U t) x G) ∧
    HasDerivAt (fun τ => U τ x)
      (δ * (∑ i, J i) + ∫ y, pressureTerm s c k μ (U t) x G y) t

def massBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (a A : ℝ) :=
  2*A * ∫ y : E, exp (-a*‖y‖)

structure Speed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (s c k a A L C : ℝ) : Prop where
  pos : 0 < C
  choice : ∃ d r, 1 ≤ d ∧ a ≤ d ∧ a^2 ≤ d ∧ 0 < r ∧ r ≤ 1 ∧ a*r ≤ 1 ∧ c*d*r ≤ k ∧
    2 * (finrank ℝ E:ℝ) * d + budget E s c k d L (massBound E a A) r < C

theorem speed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (s A L : ℝ) :
    ∃ C, Speed E s c k a A L C := by
  let d := 1+a+a^2
  have hd : 0 < d := by unfold d; positivity
  let r := min 1 (min (1/a) (k/(c*d)))
  let B := budget E s c k d L (massBound E a A) r
  refine ⟨1 + 2 * (finrank ℝ E:ℝ) * d + |B|,by positivity,
    d,r,?_,?_,?_,?_,min_le_left _ _,?_,?_,?_⟩
  · unfold d
    linarith only [ha,sq_nonneg a]
  · unfold d
    linarith only [sq_nonneg a]
  · unfold d
    linarith only [ha]
  · unfold r
    positivity
  · rw [mul_comm]
    exact (le_div_iff₀ ha).mp ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ (mul_pos hc hd)).mp ((min_le_right _ _).trans (min_le_right _ _))
  · change _ + B < _
    linarith only [le_abs_self B]

theorem comparison (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a)
    (hB : 0 < B) (hB' : B ≤ 2*A) (hη : 0 < η) (hμ : μ ≤ η)
    (hC : Speed E s c k a A L C) (hU : Smooth s c k δ μ L U)
    (h₀ : ∀ z, U 0 z ≤ B * exp (-a*‖z‖)) (hT : 0 ≤ T) (x : E) :
    U T x ≤ exp (C*T) * (B*exp (-a*‖x‖)+η*(1+‖x‖^2)) := by
  obtain ⟨d,r,hd,had,had',hr,hr',har,hcut,hlt⟩ := hC.choice
  have hd₀ := zero_lt_one.trans_le hd
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ ≤ 1 := by
    unfold e
    rw [norm_smul_of_nonneg (by positivity)]
    exact inv_mul_le_one
  have hproj : ⟪e,x⟫ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [e,hx]
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
  by_contra! h
  have h' : exp (C*T) * barrier a B η e x < U T x := by simpa [barrier,hproj] using h
  obtain ⟨t,ht,z,K,hK,heq,hdom,hder⟩ :=
    touching ha hB hη he hC.pos.le hT hU.cont hU.bounded h₀ h'
  have hK₀ := zero_lt_one.trans hK
  have hv : η ≤ U t z := by
    rw [heq]
    have hb := barrier_floor hB hη a e z
    exact hb.trans (le_mul_of_one_le_left (hη.le.trans hb) hK.le)
  have hv₀ := hη.trans_le hv
  have hm : (∫ y, U t y) ≤ massBound E a A := by
    apply (hU.mass _ ht.le).trans
    unfold massBound
    rw [← integral_const_mul]
    refine integral_mono (hU.space _ le_rfl) ((exponential_int E ha).const_mul (2*A)) ?_
    exact fun y => (h₀ _).trans (mul_le_mul_of_nonneg_right hB' (exp_pos _).le)
  obtain ⟨G,J,hG,hJ,hi,ht'⟩ := hU.eqn _ ht z
  have htouch := contact ha hB hη he hd had had' hr har hG hK₀ heq hdom
  have hp := pressure_estimate hs hc hk hd₀ hr hr' hcut ⟨hU.shift,hμ.trans hv⟩
    (hU.nonneg t ht.le) hv₀ (hU.bounded _ ht.le _) (hU.space _ ht.le) hm htouch hi
  have hj := (mul_le_mul_of_nonneg_left (trace_bound hr htouch hJ) hU.visc.1).trans
    (mul_le_of_le_one_left (by positivity) hU.visc.2)
  linarith only [hder _ ht',hp,hj,mul_lt_mul_of_pos_right hlt hv₀]

#print axioms speed
#print axioms comparison

end NonLocalLib.Application.E7Fifth
