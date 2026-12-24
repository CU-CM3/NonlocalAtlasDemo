module

public import NonLocalLib.Application.M5
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# M5 · The closed rectangular grid and finite time history

Bates, Brown and Han (2009), §§2–3, PDF pp. 2–3 and 6–8.
https://www.math.ualberta.ca/ijnam/Volume-6-2009/No-1-09/2009-01-03.pdf

The same cubic reaction is used with the two spatial operators.
Time is indexed by all K+1 nodes. A solution contains exactly these
levels, so uniqueness has no dependence on a choice beyond the horizon.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M5
open NonLocalLib.Kernel.TimeStep Set

abbrev Point := ℝ × ℝ

structure Rectangle where
  L : ℝ
  W : ℝ
  T : ℝ
  M : ℕ
  N : ℕ
  K : ℕ
  length : 0 < L
  width : 0 < W
  horizon : 0 < T
  horizontal : 0 < M
  vertical : 0 < N
  steps : 0 < K

namespace Rectangle

variable (m : Rectangle)

abbrev Node := Fin (m.M+1) × Fin (m.N+1)
abbrev State := m.Node → ℝ
abbrev History := Fin (m.K+1) → m.State

def dx := 2*m.L/m.M
def dy := 2*m.W/m.N
def dt := m.T/m.K

lemma dx_pos : 0 < m.dx := div_pos (mul_pos two_pos m.length) (Nat.cast_pos.mpr m.horizontal)
lemma dy_pos : 0 < m.dy := div_pos (mul_pos two_pos m.width) (Nat.cast_pos.mpr m.vertical)
lemma dt_pos : 0 < m.dt := div_pos m.horizon (Nat.cast_pos.mpr m.steps)

def domain := Icc (-m.L) m.L ×ˢ Icc (-m.W) m.W

def offsets := Icc (-(2*m.L)) (2*m.L) ×ˢ Icc (-(2*m.W)) (2*m.W)

def point (i : m.Node) : Point :=
  (-m.L + (i.1.val:ℝ)*m.dx, -m.W + (i.2.val:ℝ)*m.dy)

lemma coordinate {L : ℝ} {M : ℕ} (hL : 0 < L) (hM : 0 < M) (i : Fin (M+1)) :
    -L + (i.val:ℝ)*(2*L/M) ∈ Icc (-L) L := by
  have h : (i.val:ℝ) ≤ M := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  have he : (M:ℝ)*(2*L/M) = 2*L := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')
  have hi := (mul_le_mul_of_nonneg_right h (show 0 ≤ 2*L/M by positivity)).trans_eq he
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [hi]⟩

lemma point_mem (i : m.Node) : m.point i ∈ m.domain :=
  ⟨coordinate m.length m.horizontal i.1, coordinate m.width m.vertical i.2⟩

lemma delta_mem (i j : m.Node) : m.point j - m.point i ∈ m.offsets := by
  obtain ⟨⟨ix,ix'⟩,⟨iy,iy'⟩⟩ := m.point_mem i
  obtain ⟨⟨jx,jx'⟩,⟨jy,jy'⟩⟩ := m.point_mem j
  constructor
  · change (m.point j).1 - (m.point i).1 ∈ Icc _ _
    constructor <;> linarith only [ix,ix',jx,jx']
  · change (m.point j).2 - (m.point i).2 ∈ Icc _ _
    constructor <;> linarith only [iy,iy',jy,jy']

lemma time_le (k : Fin (m.K+1)) : (k.val:ℝ) * m.dt ≤ m.T := by
  have h : (k.val:ℝ) ≤ m.K := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  exact (mul_le_mul_of_nonneg_right h m.dt_pos.le).trans_eq
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr m.steps.ne'))

/-- Supremum of the absolute value, attained for continuous data on
the two closed rectangles considered here. -/
def amplitude (S : Set Point) (f : Point → ℝ) := sSup ((fun z => |f z|) '' S)

lemma le_amplitude {S : Set Point} {f : Point → ℝ} (hS : IsCompact S)
    (hf : ContinuousOn f S) {z : Point} (hz : z ∈ S) : |f z| ≤ amplitude S f := by
  obtain ⟨x,hx,hm⟩ := hS.exists_isMaxOn ⟨z,hz⟩ hf.abs
  have ht : IsGreatest ((fun z => |f z|) '' S) |f x| := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  rw [amplitude, ht.csSup_eq]
  exact hm hz

def sample (f : Point → ℝ) : m.State := fun i => f (m.point i)

lemma initial_bound {f : Point → ℝ} (hf : ContinuousOn f m.domain) (i : m.Node) :
    |m.sample f i| ≤ amplitude m.domain f :=
  le_amplitude (isCompact_Icc.prod isCompact_Icc) hf (m.point_mem i)

lemma amplitude_nonneg {f : Point → ℝ} (hf : ContinuousOn f m.domain) :
    0 ≤ amplitude m.domain f :=
  (abs_nonneg _).trans (m.initial_bound hf (0,0))

def maximum (u : m.State) := Finset.univ.sup' Finset.univ_nonempty (fun i => |u i|)

lemma maximum_le {u : m.State} {B : ℝ} (h : ∀ i, |u i| ≤ B) : m.maximum u ≤ B :=
  Finset.sup'_le _ _ (fun i _ => h i)

#print axioms delta_mem
#print axioms initial_bound

end Rectangle
end NonLocalLib.Application.M5
