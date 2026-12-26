module

public import NonLocalLib.Application.N12Stencil
public import NonLocalLib.Application.N12Weights
public import NonLocalLib.Application.N12Symbol
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · from matching coefficients to operators and complex Fourier modes

Seleson, Du and Parks, SAND2016-7606J, 25 July 2016, pp. 5–10, 15–21, 25–26.
https://www.osti.gov/servlets/purl/1297917
PDF SHA-256 78c34da67e234d944bd60628352ae0028c1981d797994ab39053f27131ecf4a1.

The interior formulas start after the quadrature rule has been specified.
In the modal calculation (67)–(69) the dilation is multiplied by h and
the load by h². Neither an infinite Fourier series nor a boundary extrapolation
is needed for the single-mode statement.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12Algebra
open NonLocalLib.Application.N12 Real Set
open scoped ComplexConjugate

def reproduces (K h r α : ℝ) : Prop :=
  ∀ (u : ℝ → ℝ) (x : ℝ), clipped K h r α u x =
    K * (u (x+h) - 2*u x + u (x-h)) / h^2

/-- A quadratic datum detects a wrong coefficient at every positive step. -/
theorem operator_iff {K h r α : ℝ} (hK : K ≠ 0) (hh : 0 < h)
    (hr : 0 < r) (ha : α < 3) : reproduces K h r α ↔ multiplier α r = 1 := by
  constructor
  · intro op
    have test := op (fun x => x^2) 0
    rw [clipped_factor hh hr ha] at test
    have q : K * ((0+h)^2 - 2*(0:ℝ)^2 + (0-h)^2) / h^2 = 2*K := by
      field_simp
      ring
    rw [q] at test
    exact (mul_right_cancel₀ (show 2*K ≠ 0 by positivity)) (test.trans (one_mul _).symm)
  · intro a u x
    rw [clipped_factor hh hr ha,a,one_mul]

/-- Equation (14). One pair of root enclosures works for every nonzero
elastic modulus and every positive grid spacing. -/
theorem all_stencils :
    ∃ a ∈ Icc (0.557:ℝ) 0.559, ∃ b ∈ Icc (1.383:ℝ) 1.385,
    ∀ (K h r : ℝ), K ≠ 0 → 0 < h → r ∈ Ioc (1/2:ℝ) (3/2) →
      (reproduces K h r 0 ↔ r = a ∨ r = b) ∧
      (reproduces K h r 1 ↔ r = 1) ∧ ¬ reproduces K h r 2 := by
  obtain ⟨⟨a,ha,b,hb,key⟩, one, two⟩ := exact_matching
  refine ⟨a,ha,b,hb,?_⟩
  intro K h r hK hh hr
  have h : 0 < r := lt_trans (by norm_num) hr.1
  rw [operator_iff hK hh h (by norm_num : (0:ℝ) < 3),
    operator_iff hK hh h (by norm_num : (1:ℝ) < 3),
    operator_iff hK hh h (by norm_num : (2:ℝ) < 3)]
  exact ⟨key r h, one r h, two r h⟩

/-- The two rows of (103)–(104), with the mixed differences swapped. -/
def rowsMatch (K G a d L D : ℝ) : Prop :=
  ∀ (xx yy xy : ℝ × ℝ),
    Weights.discrete K G (a*L) (d*D) xx.1 yy.1 xy.2 =
      Weights.classical K G xx.1 yy.1 xy.2 ∧
    Weights.discrete K G (a*L) (d*D) yy.2 xx.2 xy.1 =
      Weights.classical K G yy.2 xx.2 xy.1

theorem both_rows {G d D : ℝ} (hg : 0 < G) (hd : 0 < d) (hD : 0 < D)
    (K a L : ℝ) : rowsMatch K G a d L D ↔ a*L = 2 * (d*D) := by
  rw [← Weights.row_match (K:=K) hg (mul_pos hd hD)]
  exact ⟨fun h A B C => (h (A,0) (B,0) (0,C)).1,fun h _ _ _ => ⟨h _ _ _, h _ _ _⟩⟩

theorem shared_factor {G d D z : ℝ} (hg : 0 < G) (hd : 0 < d) (hD : 0 < D)
    (hz : 0 < z) (K a L : ℝ) : rowsMatch K G a d (z*L) (z*D) ↔ a*L = 2*(d*D) := by
  rw [both_rows hg hd (mul_pos hz hD),mul_left_comm a z L,mul_left_comm d z D,
    mul_left_comm 2 z (d*D),mul_right_inj' hz.ne']

def component (p q : ℝ) := sin p * (1+cos q) / 2

theorem trig (p : ℝ) :
    (1+cos p)/2 = cos (p/2)^2 ∧ 2*(1-cos p) = 4*sin (p/2)^2 := by
  have a : cos p = 2 * cos (p/2)^2 - 1 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul (p/2)
  constructor <;> linarith [sin_sq_add_cos_sq (p/2)]

theorem comp_eq (p q : ℝ) : component p q = Mode.axial p q := by
  rw [component, Mode.axial, mul_div_assoc, (trig q).1]

def dilation (p q : ℝ) (v w : ℂ) :=
  Complex.I * ((component p q : ℂ)*v + (component q p : ℂ)*w)

def load (p q K G : ℝ) (v w : ℂ) :=
  -(((K-2*G:ℝ) : ℂ) * dilation p q v w * Complex.I * (component p q : ℂ) +
    (4:ℂ)*G * (v * (((cos p-1) + (cos p*cos q-1)/2 : ℝ) : ℂ)
      - w * ((sin p*sin q/2 : ℝ) : ℂ)))

def row (p q K G : ℝ) (v w : ℂ) :=
  (K:ℂ) * ((Mode.axial p q : ℂ)^2*v +
    (Mode.axial p q : ℂ)*(Mode.axial q p : ℂ)*w) +
    (2:ℂ)*G * ((Mode.diagonal p q : ℂ)*v + (Mode.coupling p q : ℂ)*w)

set_option maxHeartbeats 1800000 in
theorem split_row (p q K G : ℝ) (v w : ℂ) :
    load p q K G v w = row p q K G v w := by
  have e : cos p - 1 = -2 * sin (p/2)^2 := by linarith [(trig p).2]
  unfold load dilation row
  rw [comp_eq,comp_eq,e]
  have i (a : ℂ) : Complex.I * a * Complex.I = -a := by
    rw [mul_right_comm,Complex.I_mul_I,neg_one_mul]
  rw [mul_assoc _ (Complex.I * _),i]
  unfold Mode.axial Mode.diagonal Mode.coupling
  push_cast
  ring

/-- Pair both Fourier equations with the conjugate displacement. -/
def work (p q K G h : ℝ) (v w : ℂ) :=
  (conj v * load p q K G v w + conj w * load q p K G w v) / (h:ℂ)^2

theorem coupling_swap (p q : ℝ) : Mode.coupling q p = Mode.coupling p q := by
  unfold Mode.coupling
  ring

set_option maxHeartbeats 3800000 in
theorem work_eq (p q K G h : ℝ) (v w : ℂ) :
    work p q K G h v w =
      (((K * (Mode.bulk p q v.re w.re + Mode.bulk p q v.im w.im) +
        2*G * (Mode.shear p q v.re w.re + Mode.shear p q v.im w.im)) / h^2 : ℝ) : ℂ) := by
  rw [work,split_row,split_row,Complex.ofReal_div,Complex.ofReal_pow]
  apply congrArg (fun z : ℂ => z / (h:ℂ)^2)
  unfold row
  rw [coupling_swap p q]
  unfold Mode.bulk Mode.shear
  apply Complex.ext <;> simp [pow_two] <;> ring

def hermitian (p q K G : ℝ) (v w : ℂ) :=
  K * (Mode.bulk p q v.re w.re + Mode.bulk p q v.im w.im) +
    2*G * (Mode.shear p q v.re w.re + Mode.shear p q v.im w.im)

theorem semidefinite (p q : ℝ) (v w : ℂ) :
    0 ≤ Mode.bulk p q v.re w.re + Mode.bulk p q v.im w.im ∧
    0 ≤ Mode.shear p q v.re w.re + Mode.shear p q v.im w.im := by
  have hr := Mode.energy p q v.re w.re 1 1 zero_le_one zero_le_one
  have hi := Mode.energy p q v.im w.im 1 1 zero_le_one zero_le_one
  exact ⟨add_nonneg hr.1 hi.1,add_nonneg hr.2.1 hi.2.1⟩

/-- For a complex mode the result is real and nonnegative. This
includes zero wave numbers and modes where one diagonal vanishes. -/
theorem complex_mode {K G h : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G) (hh : 0 < h)
    (k l : ℤ) (v w : ℂ) :
    let p := k*h
    let q := l*h
    (work p q K G h v w).im = 0 ∧
    (work p q K G h v w).re = hermitian p q K G v w / h^2 ∧
    0 ≤ (work p q K G h v w).re := by
  intro p q
  have nonneg := semidefinite p q v w
  rw [work_eq,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,rfl,div_nonneg (add_nonneg (mul_nonneg hK nonneg.1)
     (mul_nonneg (by positivity) nonneg.2)) (sq_pos_of_pos hh).le⟩

/- Integer modes on the square grid. For a mode centered at a node,
the neighbors multiply its amplitude by the four phases below. -/
def turn (x : ℝ) : ℂ := (cos x : ℂ) + Complex.I * sin x

def first (p q : ℝ) : ℂ :=
  (turn p-turn (-p))/4 +
  (turn p*turn q - turn (-p)*turn q + turn p*turn (-q) - turn (-p)*turn (-q))/8

def second (p q : ℝ) : ℂ :=
  (turn p - 2 + turn (-p))/2 +
  (turn p*turn q + turn p*turn (-q) + turn (-p)*turn q + turn (-p)*turn (-q) - 4)/8

def mixed (p q : ℝ) : ℂ :=
  (turn p*turn q - turn p*turn (-q) - turn (-p)*turn q + turn (-p)*turn (-q))/8

theorem translated (x y : ℝ) : turn (x+y) = turn x * turn y := by
  unfold turn
  rw [cos_add,sin_add]
  push_cast
  have m (a b : ℂ) : Complex.I*a*(Complex.I*b) = -(a*b) := by
    rw [mul_mul_mul_comm,Complex.I_mul_I,neg_one_mul]
  simp only [add_mul,mul_add,m]
  ring

theorem sampled_mode (k l i j a b : ℤ) (h : ℝ) :
    turn (((i+a:ℤ):ℝ)*(k*h) + ((j+b:ℤ):ℝ)*(l*h)) =
      turn ((i:ℝ)*(k*h) + (j:ℝ)*(l*h)) * turn ((a:ℝ)*(k*h)) * turn ((b:ℝ)*(l*h)) := by
  rw [← translated,← translated]
  push_cast
  congr 1
  ring

theorem first_eq (p q : ℝ) : first p q = Complex.I * component p q := by
  unfold first turn component
  simp only [cos_neg,sin_neg]
  push_cast
  ring

theorem second_eq (p q : ℝ) : second p q =
    (((cos p-1)+(cos p*cos q-1)/2 : ℝ) : ℂ) := by
  unfold second turn
  simp only [cos_neg,sin_neg]
  push_cast
  ring

theorem mixed_eq (p q : ℝ) : mixed p q = -((sin p*sin q/2 : ℝ) : ℂ) := by
  unfold mixed turn
  simp only [cos_neg,sin_neg]
  push_cast
  calc
    _ = (Complex.I * Complex.I) * (Complex.sin p*Complex.sin q/2) := by ring
    _ = _ := by rw [Complex.I_mul_I,neg_one_mul]

def eight (p q K G : ℝ) (v w : ℂ) :=
  -(((K-2*G:ℝ) : ℂ) * (first p q * v + first q p * w) * first p q +
    (4:ℂ)*G * (v * second p q + w * mixed p q))

theorem from_stencil (p q K G : ℝ) (v w : ℂ) :
    eight p q K G v w = load p q K G v w := by
  rw [eight,first_eq,first_eq,second_eq,mixed_eq,load,dilation]
  ring

/-- Step from the matched eight shifts to the complex positivity
claim, including both polarizations and every integer wave vector. -/
theorem stencil_energy {K G h : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G) (hh : 0 < h)
    (k l : ℤ) (v w : ℂ) :
    let p := k*h
    let q := l*h
    let energy := (conj v * eight p q K G v w + conj w * eight q p K G w v) / (h:ℂ)^2
    energy.im = 0 ∧ 0 ≤ energy.re := by
  intro p q energy
  have res := complex_mode hK hG hh k l v w
  unfold energy
  rw [from_stencil,from_stencil]
  exact ⟨res.1,res.2.2⟩

/-- The volume rule (58) gives exactly the coefficients required by
(41)–(42), including the common factor. -/
theorem half_weights {h δ α : ℝ} (hh : 0 < h) (hd : 0 < δ) (ha : α < 4) :
    let m := Weights.volume α δ
    let L := Weights.axial α δ h
    let D := Weights.diagonal α δ h
    let a := Weights.influence α h
    let d := Weights.influence α (√2*h)
    4*h^2/m * a*L = 1/2 ∧ 4*h^2/m * (2*d)*D = 1/2 := by
  have pos : 0 < Weights.volume α δ := by
    have bound : 0 < 4-α := by linarith
    unfold Weights.volume
    positivity
  have ax : 0 < Weights.influence α h := by unfold Weights.influence; positivity
  have dg : 0 < Weights.influence α (√2*h) := by unfold Weights.influence; positivity
  dsimp only [Weights.axial,Weights.diagonal]
  generalize Weights.influence α (√2*h) = y at dg ⊢
  constructor <;> field_simp <;> ring

/-- The same analytical choice of weights solves both normalized coefficient
rows, before and after arbitrary common positive rescaling. -/
theorem weighted_rows {h δ α G z : ℝ} (hh : 0 < h) (hd : 0 < δ) (ha : α < 4)
    (hg : 0 < G) (hz : 0 < z) (K : ℝ) :
    rowsMatch K G (Weights.influence α h) (Weights.influence α (√2*h))
      (z*Weights.axial α δ h) (z*Weights.diagonal α δ h) := by
  have dv : 0 < Weights.influence α (√2*h) := by unfold Weights.influence; positivity
  have av : 0 < Weights.influence α h := by unfold Weights.influence; positivity
  rw [shared_factor hg dv (Weights.analytical_rule hh hd ha).2.1 hz]
  unfold Weights.axial Weights.diagonal
  generalize Weights.influence α (√2*h) = y at dv ⊢
  field_simp
  ring

#print axioms operator_iff
#print axioms all_stencils
#print axioms both_rows
#print axioms shared_factor
#print axioms trig
#print axioms comp_eq
#print axioms split_row
#print axioms coupling_swap
#print axioms work_eq
#print axioms semidefinite
#print axioms complex_mode
#print axioms translated
#print axioms sampled_mode
#print axioms first_eq
#print axioms second_eq
#print axioms mixed_eq
#print axioms from_stencil
#print axioms stencil_energy
#print axioms half_weights
#print axioms weighted_rows

end NonLocalLib.Application.N12Algebra
