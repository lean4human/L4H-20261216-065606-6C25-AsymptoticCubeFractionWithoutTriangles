import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Hom.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

abbrev Pt778 (d : ℕ) := Fin d → ℝ

noncomputable def dim778 {d : ℕ} (S : Finset (Pt778 d)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (S : Set (Pt778 d)))

def supporting778 {d : ℕ} (S T : Finset (Pt778 d)) : Prop :=
  T.Nonempty ∧ ∃ L : Pt778 d →ₗ[ℝ] ℝ, ∃ a : ℝ,
    (∀ x ∈ S, L x ≤ a) ∧ ∀ x ∈ S, (x ∈ T ↔ L x = a)

noncomputable def faces778 {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) :
    Finset (Finset (Pt778 d)) := by
  classical
  exact S.powerset.filter fun T => supporting778 S T ∧ dim778 T = k

noncomputable def f778 {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) : ℕ :=
  (faces778 S k).card

abbrev Lattice778 {d : ℕ} (S : Finset (Pt778 d)) :=
  {T : Finset (Pt778 d) // T ⊆ S ∧ (T = ∅ ∨ supporting778 S T)}

def same778 {d e : ℕ} (S : Finset (Pt778 d)) (T : Finset (Pt778 e)) : Prop :=
  Nonempty (Lattice778 S ≃o Lattice778 T)

noncomputable def cube778 (k : ℕ) : Finset (Pt778 k) := by
  classical
  exact (Finset.univ : Finset (Fin k → Bool)).image fun b i => if b i then 1 else 0

noncomputable def incident778 {d : ℕ} (S T : Finset (Pt778 d)) (k : ℕ) : ℕ := by
  classical
  exact ((faces778 S k).filter fun U => U ⊆ T ∨ T ⊆ U).card

def simple778 {d : ℕ} (S : Finset (Pt778 d)) : Prop :=
  ∀ V ∈ faces778 S 0, incident778 S V (d-1) = d

noncomputable def cubical778 {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) : ℕ := by
  classical
  exact ((faces778 S k).filter fun T => same778 T (cube778 k)).card

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    ∀ S : Finset (Pt778 d), S.Nonempty → dim778 S = d → simple778 S →
      (∀ T ∈ faces778 S 2, f778 T 0 ≠ 3) →
        (1 - ε) * (f778 S k : ℝ) < (cubical778 S k : ℝ)