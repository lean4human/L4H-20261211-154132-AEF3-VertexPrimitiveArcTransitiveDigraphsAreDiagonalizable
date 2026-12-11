import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (arc : V → V → Prop),
    (∀ u, ¬ arc u u) →
    let isAutomorphism : Equiv.Perm V → Prop := fun e =>
      ∀ u v, arc (e u) (e v) ↔ arc u v
    let vertexTransitive : Prop :=
      ∀ u v : V, ∃ e : Equiv.Perm V, isAutomorphism e ∧ e u = v
    let onlyTrivialInvariantPartitions : Prop :=
      ∀ r : Setoid V,
        (∀ e : Equiv.Perm V, isAutomorphism e →
          ∀ u v : V, r.r (e u) (e v) ↔ r.r u v) →
        (∀ u v : V, r.r u v ↔ u = v) ∨ (∀ u v : V, r.r u v)
    let arcTransitive : Prop :=
      ∀ u v x y : V, arc u v → arc x y →
        ∃ e : Equiv.Perm V, isAutomorphism e ∧ e u = x ∧ e v = y
    let A : Matrix V V ℂ :=
      open Classical in fun u v => if arc u v then 1 else 0
    let diagonalizable : Prop :=
      open Classical in
        ∃ (P : Matrix V V ℂ) (d : V → ℂ),
          IsUnit P ∧ A * P = P * Matrix.diagonal d
    vertexTransitive → onlyTrivialInvariantPartitions → arcTransitive → diagonalizable
