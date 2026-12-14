import Mathlib

open SimpleGraph
open scoped Sym2

abbrev JoinedVertex {p : ℕ} (size : Fin p → ℕ) :=
  Option (Σ i : Fin p, Fin (size i))

def joinedAt {p : ℕ} {size : Fin p → ℕ} (i : Fin p) (v : Option (Fin (size i))) :
    JoinedVertex size := v.map fun j => ⟨i,j⟩

def joinedGraph {p : ℕ} {size : Fin p → ℕ}
    (parts : ∀ i : Fin p, SimpleGraph (Option (Fin (size i)))) : SimpleGraph (JoinedVertex size) :=
  SimpleGraph.fromEdgeSet {edge | ∃ (i : Fin p) (x y : Option (Fin (size i))),
    (parts i).Adj x y ∧ edge = s(joinedAt i x,joinedAt i y)}

noncomputable def doubledWiener {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, ∑ w : V, G.dist v w

def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) (size : Fin p → ℕ) (parts : ∀ i : Fin p, SimpleGraph (Option (Fin (size i)))),
    (∀ i, (parts i).Connected) →
    let others := ∑ i, size i
    (joinedGraph parts).Connected ∧
    doubledWiener (joinedGraph parts) =
      ∑ i, (doubledWiener (parts i) + 2*(others-size i)*(∑ v, (parts i).dist none v))
