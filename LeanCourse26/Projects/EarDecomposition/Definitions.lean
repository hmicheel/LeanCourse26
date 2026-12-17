
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace SimpleGraph

universe u
variable {V : Type u}

/-- `P` is a *path ear* over `H`: `P` is the subgraph traced by a path of
positive length whose two distinct endpoints lie in `H`, whose other vertices
lie outside `H`, and which uses no edge of `H`.-/
def IsPathEar {G : SimpleGraph V} (H P : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ u ≠ v ∧ p.toSubgraph = P ∧
    u ∈ H.verts ∧ v ∈ H.verts ∧
    (∀ w ∈ p.support, w ∈ H.verts → w = u ∨ w = v) ∧
    Disjoint H.edgeSet P.edgeSet

/-- `P` is a *circuit ear* over `H`: `P` is the subgraph traced by a cycle
that meets `H` in exactly one vertex. -/
def IsCircuitEar {G : SimpleGraph V} (H P : G.Subgraph) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.toSubgraph = P ∧
    u ∈ H.verts ∧ (∀ w ∈ c.support, w ∈ H.verts → w = u)

/-- `P` is an ear over `H`: a path ear or a circuit ear. -/
def IsEar {G : SimpleGraph V} (H P : G.Subgraph) : Prop :=
  IsPathEar H P ∨ IsCircuitEar H P

/-- `EarBuilt G Q H`: the subgraph `H` of `G` can be built from a single
vertex by repeatedly adjoining ears `P` over the current subgraph `H'`
that satisfy the extra condition `Q H' P`. -/
inductive EarBuilt (G : SimpleGraph V) (Q : G.Subgraph → G.Subgraph → Prop) :
    ℕ → G.Subgraph → Prop
  | root (v : V) : EarBuilt G Q 0 (G.singletonSubgraph v)
  | step {k: ℕ}{H P : G.Subgraph} :
      EarBuilt G Q k H → IsEar H P → Q H P → EarBuilt G Q (k+1) (H ⊔ P)

/-- Extra condition for *open* ear decompositions: every ear is a path ear,
except that the first ear.-/
def IsOpenStep {G : SimpleGraph V} (H P : G.Subgraph) : Prop :=
  H.verts.Subsingleton ∨ IsPathEar H P

/-- Extra condition for *odd* ear decompositions: every ear has odd length.-/
def IsOddStep {G : SimpleGraph V} (_H P : G.Subgraph) : Prop :=
  Odd P.edgeSet.ncard

/-- `G` has an ear decomposition: the inclusion wise maximal subgraph `⊤`
can be built from ears.-/
def HasEarDecomposition (G : SimpleGraph V) : Prop :=
  ∃k : ℕ , EarBuilt G (fun _ _ => True) k ⊤

/-- `G` has an open ear decomposition. -/
def HasOpenEarDecomposition (G : SimpleGraph V) : Prop :=
  ∃k : ℕ ,EarBuilt G IsOpenStep k ⊤

/-- `G` has an odd ear decomposition. -/
def HasOddEarDecomposition (G : SimpleGraph V) : Prop :=
  ∃k : ℕ ,EarBuilt G IsOddStep k ⊤
