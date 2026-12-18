
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic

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
    H.edgeSet ∩ P.edgeSet = ∅ -- necessary for paths of length 1 (trivial ears)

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




-- Theorems

/--A path ear is edge disjoint from the current subgraph-/
theorem IsPathEar.edgeDisjoint {G: SimpleGraph V} {H P : G.Subgraph}
    (h: IsPathEar H P ) : H.edgeSet ∩ P.edgeSet = ∅ := by
    unfold IsPathEar at h
    rcases h with
    ⟨u, v, p, hp, huv, hP, hu, hv, hsupp, hdisj⟩
    exact hdisj

/--A circuit ear is edge disjoint from the current subgraph-/
theorem IsCircuitEar.edgeDisjoint{G: SimpleGraph V} {H P : G.Subgraph}
    (h: IsCircuitEar H P ) : H.edgeSet ∩ P.edgeSet = ∅ := by
    unfold IsCircuitEar at h
    rcases h with
    ⟨u, c, hc, hP, hu, hsupp⟩
    by_contra h'
    push Not at h'
    obtain ⟨e, he⟩ := h'
    rcases e with ⟨x, y⟩
    change s(x, y) ∈ H.edgeSet ∩ P.edgeSet at he
    have heH : s(x, y) ∈ H.edgeSet := he.1
    have heP : s(x, y) ∈ P.edgeSet := he.2
    have heP' : s(x, y) ∈ c.toSubgraph.edgeSet := by
      simpa [← hP] using heP
    have hce : s(x, y) ∈ c.edges :=
      (SimpleGraph.Walk.mem_edges_toSubgraph c).mp heP'
    have hxsupp : x ∈ c.support :=
  SimpleGraph.Walk.mem_support_of_mem_edges hce (Sym2.mem_mk_left x y)
    have hysupp : y ∈ c.support :=
  SimpleGraph.Walk.mem_support_of_mem_edges hce (Sym2.mem_mk_right x y)
    have hxH : x ∈ H.verts :=
  H.mem_verts_of_mem_edge heH (Sym2.mem_mk_left x y)
    have hyH : y ∈ H.verts :=
  H.mem_verts_of_mem_edge heH (Sym2.mem_mk_right x y)
    have hxu : x = u := hsupp x hxsupp hxH
    have hyu : y = u := hsupp y hysupp hyH
    have hxy : ¬ (x = y) := by
      exact SimpleGraph.ne_of_adj H.spanningCoe heH
    rw[hxu, hyu] at hxy
    apply hxy
    rfl

/--A ear is edge disjoint from the current -/
theorem IsEar.edgeDisjoint {G: SimpleGraph V} {H P : G.Subgraph}
    (h: IsEar H P ) : H.edgeSet ∩ P.edgeSet = ∅ :=
    by cases h with
    | inl hpath =>
      exact IsPathEar.edgeDisjoint hpath
    | inr hcircuit =>
      exact IsCircuitEar.edgeDisjoint hcircuit

/-- Adjoining an ear adds exactly one more edge than it adds vertices:
|V(H ⊔ P)| - |V(H)| + 1 = |E(H ⊔ P)| - |E(H)| -/
theorem IsEar.ncard_add_one [Finite V] {G : SimpleGraph V} {H P : G.Subgraph}
    (h : IsEar H P) :
    (H ⊔ P).verts.ncard + 1 + H.edgeSet.ncard
      = H.verts.ncard + (H ⊔ P).edgeSet.ncard := by
  simp
  have h' : (P.verts \ H.verts).ncard + 1 = (P.edgeSet \ H.edgeSet).ncard := by
    cases h with
    | inl hpath =>
      obtain ⟨u, v, p, hp_path, huv, hP, huH, hvH, hmeet, hdisj⟩ := hpath
      have h2 : (P.verts \ H.verts).ncard = (P.verts).ncard - 2 := by
        have hinter: P.verts ∩ H.verts = {u,v} := by
          sorry
        rw [<- Set.sdiff_self_inter]
        rw [hinter]
        have hsub : ({u, v} : Set V) ⊆ P.verts :=
          hinter ▸ Set.inter_subset_left
        rw [Set.ncard_sdiff hsub, Set.ncard_pair huv]
      rw [h2]
      have he : (P.edgeSet \ H.edgeSet).ncard = P.edgeSet.ncard := by
        rw [<- Set.sdiff_self_inter]
        rw [Set.inter_comm]
        rw [hdisj]
        rw [Set.sdiff_empty]
      rw [he]
      subst hP
      have hes : p.toSubgraph.edgeSet.ncard = p.edges.length := by
        sorry
      have hvs : p.toSubgraph.verts.ncard = p.support.length := by
        sorry
      rw [hes, hvs]
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_edges]

      have hpos : 0 < p.length := by
        cases p with
        | nil => exact (huv rfl).elim
        | cons _ _ => simp

      omega
    | inr hcircuit =>
      obtain ⟨u, c, hc_cycle, hP, huH, hmeet⟩ := hcircuit
      subst hP
      sorry

  rw[Set.union_comm,  <- Set.ncard_sdiff_add_ncard, Set.union_comm,
   <-Set.ncard_sdiff_add_ncard, <- h']
  omega

/-- Invariant: #ears + |V(H)| = |E(H)| + 1.-/
theorem EarBuilt.ncard_eq [Finite V] {G : SimpleGraph V}
    {Q : G.Subgraph → G.Subgraph → Prop} {k : ℕ} {H : G.Subgraph}
    (h : EarBuilt G Q k H) :
    k + H.verts.ncard = H.edgeSet.ncard + 1 := by
  induction h with
  | root v => simp
  | step _ hP _ ih =>
    have := hP.ncard_add_one
    omega

/-- The number of ears of any ear decomposition of G is |E| - |V| + 1 -/
theorem EarBuilt.card_ears [Finite V] {G : SimpleGraph V} {n : ℕ}
    (h : EarBuilt G (fun _ _ => True) n ⊤) :
    n + Nat.card V = G.edgeSet.ncard + 1 := by
  simpa using h.ncard_eq
