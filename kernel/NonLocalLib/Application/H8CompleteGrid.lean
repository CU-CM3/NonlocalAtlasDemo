module

public import NonLocalLib.Application.H8CompleteTime
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Finite Dirichlet grid and solvability of (3.2)

Stynes, O'Riordan and Gracia (2017), (1.1), (3.1)–(3.2),
PDF pp. 1–2 and 7. The unknowns comprise all (M+1)(N+1) values.
Both endpoints have initial data at time zero and Dirichlet data
only at positive times. The solvability proof works on any
increasing time grid starting at zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete
open NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep NonLocalLib.Application.H8

/-- Indices 0 through M, including both boundary points. -/
abbrev Sites (M : ℕ) := Fin (M+1)

/-- An array indexed first by time, then space. -/
abbrev Table (M N : ℕ) := Fin (N+1) → Sites M → ℝ

variable {M N n : ℕ} {α L p h : ℝ} {c φ : ℝ → ℝ} {f u : ℝ → ℝ → ℝ} {t : ℕ → ℝ}

def inside (M : ℕ) : Set (Sites M) := {i | 0 < i.val ∧ i.val < M}

def left (i : Sites M) : Sites M := ⟨i.val - 1, by omega⟩

def right (i : Sites M) : Sites M := ⟨min (i.val+1) M, by omega⟩

def point (h : ℝ) (i : Sites M) : ℝ := node h i.val

theorem position (hM : 0 < M) (hL : 0 < L) (i : Sites M) :
    point (L/M) i ∈ Set.Icc 0 L := by
  have hm := node_mono (show 0 < L / M by positivity)
  exact ⟨(node_zero _).symm.le.trans (hm.monotone (Nat.zero_le i.val)),
    (hm.monotone (Nat.le_of_lt_succ i.isLt)).trans (node_end hM).le⟩

theorem interior_position (hM : 0 < M) (hL : 0 < L) {i : Sites M}
    (hi : i ∈ inside M) : point (L/M) i ∈ Set.Ioo 0 L := by
  have hm := node_mono (show 0 < L / M by positivity)
  exact ⟨(node_zero _).symm.le.trans_lt (hm hi.1), (hm hi.2).trans_le (node_end hM).le⟩

theorem endpoint (hM : 0 < M) {i : Sites M} (hi : i ∉ inside M) :
    point (L/M) i = 0 ∨ point (L/M) i = L := by
  change ¬(0 < i.val ∧ i.val < M) at hi
  rcases show i.val = 0 ∨ i.val = M by omega with h₀|h₁
  · left
    rw [point, h₀, node_zero]
  · right
    rw [point, h₁, node_end hM]

theorem neighbors {i : Sites M} (hi : i ∈ inside M) :
    point h (left i) = point h i - h ∧ point h (right i) = point h i + h := by
  have e : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi.1
  refine ⟨eq_sub_iff_add_eq.mpr ?_, ?_⟩
  · change node h (i.val-1) + h = node h i.val
    rw [← node_succ, e]
  · change node h (min (i.val+1) M) = node h i.val + h
    rw [min_eq_left hi.2, node_succ]

/-- Total extension to allow a natural-number time index in the
memory formula. No row at n ≤ N reads past n. -/
def lift (V : Table M N) (n : ℕ) : Sites M → ℝ := V ⟨min n N, by omega⟩

@[simp] theorem lift_fin (V : Table M N) (k : Fin (N+1)) :
    lift V k.val = V k := by
  unfold lift
  exact congrArg V (Fin.ext (min_eq_left (Nat.le_of_lt_succ k.isLt)))

def sample (h : ℝ) (t : ℕ → ℝ) (u : ℝ → ℝ → ℝ) (n : ℕ) (i : Sites M) :=
  u (point h i) (t n)

/-- The unscaled equations in (3.2a), with (3.2c) on the
initial line and (3.2b) on the two sides at positive times. -/
structure Scheme (α p h : ℝ) (t : ℕ → ℝ) (c φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (V : Table M N) : Prop where
  initial : ∀ i, lift V 0 i = φ (point h i)
  boundary : ∀ n, 0 < n → n ≤ N → ∀ i ∉ inside M, lift V n i = 0
  equation : ∀ n, 0 < n → n ≤ N → ∀ i ∈ inside M,
    lineOp (weight α t) p h left right (fun j => c (point h j)) (lift V) n i =
      sample h t f n i

/-- The finite square system. Rows outside the interior or at
time zero are identity rows. -/
def row (α p h : ℝ) (t : ℕ → ℝ) (c : ℝ → ℝ)
    (V : Table M N) (k : Fin (N+1)) (i : Sites M) : ℝ :=
  if k.val = 0 then V k i else if 0 < i.val ∧ i.val < M then
    lineOp (weight α t) p h left right (fun j => c (point h j)) (lift V) k.val i
  else V k i

theorem row_add (V W : Table M N) (k : Fin (N+1)) (i : Sites M) :
    row α p h t c (V+W) k i = row α p h t c V k i + row α p h t c W k i := by
  have e :
      difference (weight α t k.val) (fun n => lift (V+W) n i) k.val =
        difference (weight α t k.val) (fun n => lift V n i) k.val +
          difference (weight α t k.val) (fun n => lift W n i) k.val := by
    rw [difference, difference, difference, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [lift, Pi.add_apply]
    ring
  unfold row
  split_ifs
  · rfl
  · rw [lineOp, lineOp, lineOp, e]
    simp only [lift, Pi.add_apply]
    ring
  · rfl

theorem row_smul (a : ℝ) (V : Table M N) (k : Fin (N+1)) (i : Sites M) :
    row α p h t c (a • V) k i = a * row α p h t c V k i := by
  have e :
      difference (weight α t k.val) (fun n => lift (a • V) n i) k.val =
        a * difference (weight α t k.val) (fun n => lift V n i) k.val := by
    rw [difference, difference, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [lift, Pi.smul_apply, smul_eq_mul]
    ring
  unfold row
  split_ifs
  · rfl
  · rw [lineOp, lineOp, e]
    simp only [lift, Pi.smul_apply, smul_eq_mul]
    ring
  · rfl

def system (α p h : ℝ) (t : ℕ → ℝ) (c : ℝ → ℝ) :
    Table M N →ₗ[ℝ] Table M N where
  toFun := row α p h t c
  map_add' V W := by funext k i; exact row_add V W k i
  map_smul' a V := by funext k i; exact row_smul a V k i

def data (h : ℝ) (t : ℕ → ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Table M N :=
  fun k i => if k.val = 0 then φ (point h i) else
    if 0 < i.val ∧ i.val < M then sample h t f k.val i else 0

theorem scheme_iff (V : Table M N) :
    Scheme α p h t c φ f V ↔ system α p h t c V = data h t φ f := by
  constructor
  · intro H
    funext k i
    change row α p h t c V k i = _
    unfold row data
    have lift_eq := congrFun (lift_fin V k) i
    split_ifs with hk hi
    · rw [← lift_eq, hk]
      exact H.initial i
    · exact H.equation k.val (Nat.pos_of_ne_zero hk) (Nat.le_of_lt_succ k.isLt) i hi
    · rw [← lift_eq]
      exact H.boundary k.val (Nat.pos_of_ne_zero hk) (Nat.le_of_lt_succ k.isLt) i hi
  · intro H
    have e (n : ℕ) (hn : n ≤ N) (i : Sites M) :
        (if n = 0 then lift V n i else if 0 < i.val ∧ i.val < M then
          lineOp (weight α t) p h left right (fun j => c (point h j)) (lift V) n i
        else lift V n i) =
        (if n = 0 then φ (point h i) else
          if 0 < i.val ∧ i.val < M then sample h t f n i else 0) := by
      let k : Fin (N+1) := ⟨n, Nat.lt_succ_of_le hn⟩
      have H' : row α p h t c V k i = data h t φ f k i := congrFun (congrFun H k) i
      unfold row data at H'
      rw [← lift_fin V k] at H'
      exact H'
    constructor
    · intro i
      simpa only [ite_true] using e 0 (Nat.zero_le N) i
    · intro n hn hn' i hi
      change ¬(0 < i.val ∧ i.val < M) at hi
      simpa only [ite_eq_right hn.ne', ite_eq_right hi] using e n hn' i
    · intro n hn hn' i hi
      change 0 < i.val ∧ i.val < M at hi
      simpa only [ite_eq_right hn.ne', ite_eq_left hi] using e n hn' i

/-- If two finite arrays have identical rows, the discrete
comparison principle with zero source difference forces equality. -/
theorem injective_system (ha : 0 < α) (ha' : α < 1) (ht0 : t 0 = 0)
    (ht : StrictMono t) (hp : 0 < p) (hc : ∀ i : Sites M, 0 ≤ c (point h i)) :
    Function.Injective (system (M := M) (N := N) α p h t c) := by
  intro V W H
  let op := lineOp (weight α t) p h left right (fun i : Sites M => c (point h i))
  have e (n : ℕ) (hn : n ≤ N) (i : Sites M) :
      (if n = 0 then lift V n i else if 0 < i.val ∧ i.val < M then
        op (lift V) n i else lift V n i) =
      (if n = 0 then lift W n i else if 0 < i.val ∧ i.val < M then
        op (lift W) n i else lift W n i) := by
    let k : Fin (N+1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have H' : row α p h t c V k i = row α p h t c W k i := congrFun (congrFun H k) i
    unfold row at H'
    rw [← lift_fin V k, ← lift_fin W k] at H'
    exact H'
  have h0 : ∀ i, lift V 0 i = lift W 0 i := by
    intro i
    simpa only [ite_true] using e 0 (Nat.zero_le N) i
  have hb : ∀ n ≤ N, ∀ i ∉ inside M, lift V n i = lift W n i := by
    intro n hn i hi
    change ¬(0 < i.val ∧ i.val < M) at hi
    simpa only [ite_eq_right hi, ite_self] using e n hn i
  have hres : ∀ n, 0 < n → n ≤ N → ∀ i ∈ inside M,
      (t n)^α * |op (lift V) n i - op (lift W) n i| ≤ 0 := by
    intro n hn hn' i hi
    change 0 < i.val ∧ i.val < M at hi
    have he : op (lift V) n i = op (lift W) n i := by
      simpa only [ite_eq_right hn.ne', ite_eq_left hi] using e n hn' i
    rw [he, sub_self, abs_zero, mul_zero]
  have hbound := transfer (l := left) (d := right) (h := h) (f := op (lift W))
    ha ha' ht0 (fun i j hij _ => ht hij) hp hc le_rfl h0 hb
    (fun _ _ _ _ _ => rfl) hres
  funext k i
  have he := hbound k.val (Nat.le_of_lt_succ k.isLt) i
  rw [lift_fin, lift_fin, mul_zero] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

/-- Finite-dimensional injectivity implies surjectivity for the
same square system, hence a unique discrete solution for all data. -/
theorem solvable (ha : 0 < α) (ha' : α < 1) (ht0 : t 0 = 0)
    (ht : StrictMono t) (hp : 0 < p) (hc : ∀ i : Sites M, 0 ≤ c (point h i)) :
    ∃! V : Table M N, Scheme α p h t c φ f V := by
  have hi := injective_system (N := N) ha ha' ht0 ht hp hc
  obtain ⟨V, hV⟩ := LinearMap.injective_iff_surjective.mp hi (data h t φ f)
  exact ⟨V, (scheme_iff _).mpr hV, fun W hW => hi (((scheme_iff _).mp hW).trans hV.symm)⟩

#print axioms solvable

/-- Error in the full space-time maximum norm of (3.5), over
all (M+1)(N+1) nodes, including initial time and both sides. -/
def maximum (h : ℝ) (t : ℕ → ℝ) (u : ℝ → ℝ → ℝ) (V : Table M N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N+1) =>
    Finset.univ.sup' Finset.univ_nonempty fun i : Sites M =>
      |sample h t u k.val i - V k i|

theorem maximum_le {V : Table M N} {B : ℝ}
    (bound : ∀ n ≤ N, ∀ i, |sample h t u n i - lift V n i| ≤ B) :
    maximum h t u V ≤ B := by
  apply Finset.sup'_le
  intro k _
  apply Finset.sup'_le
  intro i _
  simpa only [lift_fin] using bound k.val (Nat.le_of_lt_succ k.isLt) i

#print axioms maximum_le

end NonLocalLib.Application.H8Complete
