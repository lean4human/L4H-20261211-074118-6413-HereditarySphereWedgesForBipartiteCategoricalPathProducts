import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.Homotopy.Contractible

open Set Topology
open scoped ContinuousMap

universe u v w

def wishpool_target_prop : Prop :=
  let sphere (dimension : ℕ) :=
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (dimension + 1))) 1
  let collapseSetoid {X : Type w} (C : Set X) : Setoid X :=
    { r := fun x y => x = y ∨ (x ∈ C ∧ y ∈ C)
      iseqv := ⟨fun _ => Or.inl rfl,
        by
          rintro x y (h | ⟨hx, hy⟩)
          · exact Or.inl h.symm
          · exact Or.inr ⟨hy, hx⟩,
        by
          rintro x y z (rfl | ⟨hx, hy⟩) hz
          · exact hz
          · rcases hz with rfl | ⟨_, hz⟩
            · exact Or.inr ⟨hx, hy⟩
            · exact Or.inr ⟨hx, hz⟩⟩ }
  let wedge {J : Type w} {Z : J → Type} (basepoints : ∀ j, Z j) :=
    Quotient (collapseSetoid
      ({x | x = Sum.inl () ∨ ∃ j, x = Sum.inr ⟨j, basepoints j⟩} :
        Set (Unit ⊕ (Σ j, Z j))))
  let propertyP (X : Type u) [TopologicalSpace X] : Prop :=
    ContractibleSpace X ∨
      (∃ (J : Type w) (dimension : J → ℕ) (basepoints : ∀ j, sphere (dimension j)),
        Nonempty (X ≃ₕ wedge basepoints)) ∨
      (∃ (A : Type v) (J : A → Type w) (dimension : ∀ a, J a → ℕ)
          (basepoints : ∀ a j, sphere (dimension a j)),
        Nonempty (X ≃ₕ (Σ a : A, wedge (basepoints a))))
  let independenceSpace {V : Type u} [DecidableEq V] (G : SimpleGraph V) :=
    {x : V → ℝ // ∃ faces : Finset V,
      (faces.Nonempty ∧ G.IsIndepSet (faces : Set V)) ∧
      x ∈ convexHull ℝ ((fun a : V => Pi.single a (1 : ℝ)) '' (faces : Set V))}
  let hereditaryW {V : Type u} [DecidableEq V] (G : SimpleGraph V) : Prop :=
    ∀ S : Set V, propertyP (independenceSpace (G.induce S))
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∃ color : V → Bool, ∀ x y : V, G.Adj x y → color x ≠ color y) →
    hereditaryW G →
    ∀ n : ℕ, 0 < n →
      let product : SimpleGraph (V × Fin n) :=
        { Adj := fun x y => G.Adj x.1 y.1 ∧
            (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)
          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩ }
      hereditaryW product
