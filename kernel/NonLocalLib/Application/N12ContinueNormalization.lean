module

public import NonLocalLib.Application.N12ContinueAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · Coefficients after discrete material normalization

Seleson, Du and Parks, SAND2016-7606J (25 July 2016), pp. 24–26.
U is the product of axial influence and axial area, V is the analogous
product at a corner. The Taylor data enter as three independent slots
per component, as in the quadratic displacement calculation of §4.4.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Normalization

open NonLocalLib.Application.N12Algebra

/-- Four axial and four diagonal contributions to (96). -/
def m (h U V : ℝ) := 4*h^2*U + 4*(h^2+h^2)*V

/-- For either coordinate two axial points and four corners contribute. -/
def parallelMoment (h U V : ℝ) := 2*h^2*U + 4*h^2*V

/-- Only the corners contribute to the mixed fourth moment divided by
the squared distance in (97). -/
def mixedMoment (h V : ℝ) := 4*(h^2*h^2 / (h^2+h^2))*V

def c₁ (K G h U V : ℝ) := (K-2*G)*m h U V / parallelMoment h U V
def c₂ (G h U V : ℝ) := G*m h U V / mixedMoment h V

def normalized (K G h U V x y z : ℝ) :=
  let C := c₁ K G h U V
  let D := c₂ G h U V
  let M := m h U V
  let X := parallelMoment h U V
  let Z := mixedMoment h V
  (C/M*X + 2*D/M*Z)*(x+z) + D/M*Z*(x+y) + D/M*(X-4*Z)*x

theorem mixed {h : ℝ} (hh : 0 < h) (V : ℝ) : mixedMoment h V = 2*V*h^2 := by
  unfold mixedMoment
  have : 0 < h^2+h^2 := by positivity
  field_simp
  ring

theorem constants {h U V : ℝ} (hh : 0 < h) (hu : 0 < U) (hv : 0 < V) (K G : ℝ) :
    c₁ K G h U V = 2*K-4*G ∧ c₂ G h U V = G*m h U V/(2*V*h^2) := by
  rw [c₁, c₂, mixed hh]
  have hp : 0 < parallelMoment h U V := by unfold parallelMoment; positivity
  refine ⟨(div_eq_iff hp.ne').mpr ?_,rfl⟩
  unfold m parallelMoment
  ring

theorem coefficient {h U V : ℝ} (hh : 0 < h) (hu : 0 < U) (hv : 0 < V)
    (K G x y z : ℝ) :
    normalized K G h U V x y z = Weights.discrete K G U V x y z := by
  have hm : 0 < m h U V := by unfold m; positivity
  have hp : 0 < parallelMoment h U V := by unfold parallelMoment; positivity
  have hx : 0 < mixedMoment h V := by rw [mixed hh]; positivity
  have e : c₁ K G h U V / m h U V * parallelMoment h U V = K-2*G := by
    unfold c₁
    field_simp
  have f : c₂ G h U V / m h U V = G / mixedMoment h V := by
    unfold c₂
    field_simp
  unfold normalized
  dsimp only
  rw [e, show 2*c₂ G h U V / m h U V = 2 * (c₂ G h U V / m h U V) by ring,
    f, mixed hh, parallelMoment, Weights.discrete]
  field_simp
  ring

def matchBoth (K G h a d L D : ℝ) : Prop :=
  ∀ (xx yy xy : ℝ × ℝ),
    normalized K G h (a*L) (d*D) xx.1 yy.1 xy.2 =
      Weights.classical K G xx.1 yy.1 xy.2 ∧
    normalized K G h (a*L) (d*D) yy.2 xx.2 xy.1 =
      Weights.classical K G yy.2 xx.2 xy.1

theorem criterion {h a d L D G : ℝ} (hh : 0 < h) (ha : 0 < a) (hd : 0 < d)
    (hl : 0 < L) (he : 0 < D) (hg : 0 < G) (K : ℝ) :
    matchBoth K G h a d L D ↔ a*L = 2*(d*D) := by
  simp only [matchBoth, coefficient hh (mul_pos ha hl) (mul_pos hd he)]
  exact both_rows hg hd he K a L

-- claim: N12-result-7@2
/-- Equations (96)–(104). Calculate all three discrete moments and the
two material constants. The two normalized equations match the Navier–
Cauchy coefficients for every second derivative datum precisely under
(54). The equivalence survives any common positive scaling. Equal unit
weights and influences give an explicit mismatch. -/
theorem necessary_and_sufficient {h a d L D G : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hd : 0 < d) (hl : 0 < L) (he : 0 < D) (hg : 0 < G) (K : ℝ) :
    (matchBoth K G h a d L D ↔ a*L = 2*(d*D)) ∧
    (∀ z : ℝ, 0 < z → (matchBoth K G h a d (z*L) (z*D) ↔ a*L = 2*(d*D))) ∧
    ¬ matchBoth K G h 1 1 1 1 := by
  refine ⟨criterion hh ha hd hl he hg K, ?_,?_⟩
  · intro z hz
    rw [criterion hh ha hd (mul_pos hz hl) (mul_pos hz he) hg K,
      mul_left_comm a z L, mul_left_comm d z D, mul_left_comm 2 z (d*D), mul_right_inj' hz.ne']
  · rw [criterion hh zero_lt_one zero_lt_one zero_lt_one zero_lt_one hg K]
    norm_num

#print axioms constants
#print axioms necessary_and_sufficient

end NonLocalLib.Application.N12.Normalization
