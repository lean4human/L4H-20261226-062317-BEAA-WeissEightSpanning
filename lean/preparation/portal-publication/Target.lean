import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

def weissSpanning {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G}

def weissConnectedSpanning {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G ∧ H.Connected}

def weissEdges : List (Fin 8 × Fin 8) :=
  [(0,1),(1,2),(2,3),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),
     (6,7),(0,6),(3,6),(3,7),(4,7)]

def weissExample : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel (fun x y => (x, y) ∈ weissEdges)

def wishpool_target_prop : Prop :=
  (weissConnectedSpanning weissExample).ncard = 2 ^ 15 ∧
  (weissSpanning weissExample).ncard = 2 ^ 16
