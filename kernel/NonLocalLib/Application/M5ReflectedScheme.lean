module

public import NonLocalLib.Application.M5History
import Mathlib.Tactic.Ring

/-!
# M5 · The two-dimensional Neumann update with the first step included

Bates, Brown and Han (2009), §3, PDF pp. 6–8 (printed pp. 38–40),
equations (33)–(45), two-dimensional reading of Theorem 3.1.
https://www.math.ualberta.ca/ijnam/Volume-6-2009/No-1-09/2009-01-03.pdf

We state the version with all updates 0 ≤ k < K. The printed index
after (34) starts at 1. The two-dimensional stencil used by the proof
and its induction from level zero specify the version studied here.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M5
open NonLocalLib.Kernel.TimeStep Set
namespace Rectangle

def previous {n : ℕ} (h : 0 < n) (i : Fin (n+1)) : Fin (n+1) :=
  if i.val = 0 then ⟨1,by omega⟩ else ⟨i.val-1,by omega⟩

def following {n : ℕ} (_h : 0 < n) (i : Fin (n+1)) : Fin (n+1) :=
  if hi : i.val = n then ⟨n-1,by omega⟩ else ⟨i.val+1,by omega⟩

lemma reflect_zero {n : ℕ} (h : 0 < n) : previous h 0 = following h 0 := by
  simp [previous, following, h.ne]

lemma reflect_last {n : ℕ} (h : 0 < n) :
    previous h (Fin.last n) = following h (Fin.last n) := by
  simp [previous, following, h.ne']

variable (m : Rectangle)

def neighbours : Neighbours m.Node where
  left i := (previous m.horizontal i.1, i.2)
  right i := (following m.horizontal i.1, i.2)
  down i := (i.1, previous m.vertical i.2)
  up i := (i.1, following m.vertical i.2)

/-- The four reflected ghost-node equalities (35), also valid at corners. -/
lemma reflection (x : m.State) :
    (∀ j, x (m.neighbours.left (0,j)) = x (m.neighbours.right (0,j))) ∧
    (∀ j, x (m.neighbours.right (Fin.last m.M,j)) =
      x (m.neighbours.left (Fin.last m.M,j))) ∧
    (∀ i, x (m.neighbours.down (i,0)) = x (m.neighbours.up (i,0))) ∧
    (∀ i, x (m.neighbours.up (i,Fin.last m.N)) =
      x (m.neighbours.down (i,Fin.last m.N))) := by
  simp [neighbours, reflect_zero, reflect_last]

def laplacian (x : m.State) (i : m.Node) :=
  (x (m.neighbours.right i) - 2*x i + x (m.neighbours.left i)) / m.dx^2 +
  (x (m.neighbours.up i) - 2*x i + x (m.neighbours.down i)) / m.dy^2

def rx := m.dt / m.dx^2
def ry := m.dt / m.dy^2

lemma advance_local :
    m.advance m.laplacian = stencil m.neighbours m.rx m.ry := by
  funext x i
  unfold advance laplacian stencil rx ry
  ring

-- claim: M5-t3-1@2
/-- Unique solvability holds without the mesh restriction. With the
stated CFL condition the maximum norm has a common bound at every time
level, depending only on the final time and the initial maximum. -/
theorem reflectedScheme {f : Point → ℝ} (hf : ContinuousOn f m.domain) :
    (∃! U, m.Solves m.laplacian f U) ∧
    (m.rx + m.ry ≤ 1 / 2 → ∀ U, m.Solves m.laplacian f U → ∀ k : Fin (m.K+1),
      m.maximum (U k) ≤ Real.exp m.T * amplitude m.domain f) := by
  refine ⟨m.existsUnique_history _ _,fun hc => m.max_bound _ _ ?_⟩
  intro k i
  have hx : 0 ≤ m.rx := div_nonneg m.dt_pos.le (sq_nonneg _)
  have hy : 0 ≤ m.ry := div_nonneg m.dt_pos.le (sq_nonneg _)
  have hB := m.amplitude_nonneg hf
  have hs := (localStable (N := k.val) m.neighbours hx hy hc m.dt_pos.le
    (m.flow m.laplacian f) hB (m.initial_bound hf) (by
      intro n _
      rw [← m.advance_local]
      exact m.flow_step _ _ n)).2 i
  rw [mul_comm (Real.exp m.T)]
  exact hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (m.time_le k)) hB)

#print axioms reflection
#print axioms reflectedScheme

end Rectangle
end NonLocalLib.Application.M5
