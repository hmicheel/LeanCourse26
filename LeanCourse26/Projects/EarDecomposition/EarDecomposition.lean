
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Matching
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


/-- simple Graph is k vertex connected if removing any k vertecies leaves the graph connected-/
def IsKConnected [Finite V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Nat.card V ∧ ∀ S : Set V, S.ncard < k → (G.induce Sᶜ).Connected

/-- A simple graph is factor-critical if for every vertex v,
the induced subgraph G-v has a perfect matching. -/
def IsFactorCritical {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ M : (G.induce {v}ᶜ).Subgraph, M.IsPerfectMatching


-- Examples of ear decompositions

def triangle : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 0)}



theorem triangle_has_ear_decomposition :
    HasEarDecomposition triangle := by
  have h01 : triangle.Adj 0 1 := by simp [triangle]
  have h12 : triangle.Adj 1 2 := by simp [triangle]
  have h20 : triangle.Adj 2 0 := by simp [triangle]
  let c : triangle.Walk 0 0 :=
    .cons h01 (.cons h12 (.cons h20 .nil))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · simp
    · simp
  have key : (⊤ : triangle.Subgraph)
      = triangle.singletonSubgraph 0 ⊔ c.toSubgraph := by
    refine Subgraph.ext ?_ ?_
    · ext x
      fin_cases x <;> simp [c]
    · ext x y
      rw [show ((⊤ : triangle.Subgraph).Adj x y ↔ triangle.Adj x y) from Iff.rfl]
      simp only [c, Walk.toSubgraph, Subgraph.sup_adj, subgraphOfAdj_adj]
      fin_cases x <;> fin_cases y <;> simp [triangle]

  refine ⟨1, ?_⟩
  rw [key]
  exact EarBuilt.step (EarBuilt.root 0)
    (Or.inr ⟨0, c, hc, rfl, Set.mem_singleton _,
      fun w _ hw => hw⟩)
    trivial



-- Theorems
/-- cardinality of edgeset  is lenght of trail-/
theorem Walk.IsTrail.ncard_edgeSet{G : SimpleGraph V} {u v : V}
  {p : G.Walk u v} (hp : p.IsTrail) :
    p.toSubgraph.edgeSet.ncard = p.length := by
    classical
    have h1 : p.toSubgraph.edgeSet = ↑p.edges.toFinset := by
      ext e
      simp
    rw [h1, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hp.edges_nodup]
    aesop

/-- number of vertecies of a path is lenght (number of edges) + 1-/
theorem Walk.IsPath.ncard_verts {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.toSubgraph.verts.ncard = p.length + 1 := by
    have hvs : p.toSubgraph.verts.ncard = p.support.length := by
        classical
        have h1 : p.toSubgraph.verts = ↑p.support.toFinset := by
          ext x
          simp [SimpleGraph.Walk.verts_toSubgraph]
        rw [h1, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hp.support_nodup]
    rw [<- p.length_support]
    exact hvs

/-- cardinality of vertex set is length of cycle -/
theorem Walk.IsCycle.ncard_verts {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    c.toSubgraph.verts.ncard = c.length := by
  classical
  have hset : c.toSubgraph.verts = (c.support.tail.toFinset : Set V) := by
    ext v
    simp only [Walk.mem_verts_toSubgraph, Finset.mem_coe, List.mem_toFinset]
    cases hc_eq : c with
    | nil => exact absurd hc_eq (SimpleGraph.Walk.IsCircuit.ne_nil hc.isCircuit)
    | @cons _ w _ hadj p =>
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
      aesop
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup]
  simp [Walk.length_support]

/-- for a path ear P exactly the endpoints intersect with current subgraph H-/
theorem IsPathEar.verts_inter {G : SimpleGraph V} {H P : G.Subgraph} (h : IsPathEar H P) :
    ∃ u v, u ≠ v ∧ P.verts ∩ H.verts = {u, v} := by
    obtain ⟨u, v, p, hp_path, huv, hP, huH, hvH, hmeet, hdisj⟩ := h
    have hinter: P.verts ∩ H.verts = {u,v} := by
      ext x
      aesop
    use u
    use v

/-- for a Circuit Ear P exactly the endpoint intersects with current subraph H-/
theorem IsCircuitEar.verts_inter {G : SimpleGraph V} {H P : G.Subgraph} (h : IsCircuitEar H P) :
    ∃ u, P.verts ∩ H.verts = {u} := by
    obtain ⟨u, c, hc_cycle, hP, huH, hmeet⟩ := h
    use u
    ext x
    aesop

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

/-- Adjoining a path ear adds exactly one more edge than it adds vertices-/
theorem IsPathEar.ncard_diff [Finite V] {G : SimpleGraph V} {H P : G.Subgraph} (h : IsPathEar H P) :
    (P.verts \ H.verts).ncard + 1 = (P.edgeSet \ H.edgeSet).ncard := by
    rw [<- Set.sdiff_self_inter]
    obtain ⟨u', v', huv', h_inter⟩ := h.verts_inter
    have h_sub : ({u', v'} : Set V) ⊆ P.verts := by
      rw [← h_inter]
      exact Set.inter_subset_left
    rw[h_inter, Set.ncard_sdiff h_sub,  Set.ncard_pair huv']
    rw[<- Set.sdiff_self_inter, Set.inter_comm, IsPathEar.edgeDisjoint h]
    simp
    rw[]
    obtain ⟨_, _, p, hp_path, huv, hP, _, _, _, _⟩ := h
    subst hP
    rw[Walk.IsTrail.ncard_edgeSet hp_path.isTrail,  Walk.IsPath.ncard_verts hp_path]
    have hpos : 0 < p.length := by
        cases p with
        | nil => exact (huv rfl).elim
        | cons _ _ => simp
    omega
/-- Adjoining a circuit ear adds exactly one more edge than it adds vertices-/
theorem IsCircuitEar.ncard_diff [Finite V] {G : SimpleGraph V} {H P : G.Subgraph}
  (h : IsCircuitEar H P) :
    (P.verts \ H.verts).ncard + 1 = (P.edgeSet \ H.edgeSet).ncard := by
    rw [<- Set.sdiff_self_inter]
    obtain ⟨u', h_inter⟩ := h.verts_inter
    have h_sub : ({u'} : Set V) ⊆ P.verts := by
      rw [← h_inter]
      exact Set.inter_subset_left
    rw[h_inter, Set.ncard_sdiff h_sub]
    rw [<- Set.sdiff_self_inter, Set.inter_comm, IsCircuitEar.edgeDisjoint h]
    simp
    obtain ⟨u, c, hc_cycle, hP, huH, hmeet⟩ := h
    subst hP
    rw[Walk.IsTrail.ncard_edgeSet hc_cycle.isTrail,  Walk.IsCycle.ncard_verts hc_cycle]
    have hpos : 0 < c.length := by
        cases c with
        | nil => aesop
        | cons _ _ => simp
    omega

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
      exact IsPathEar.ncard_diff hpath
    | inr hcircuit =>
      exact IsCircuitEar.ncard_diff hcircuit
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



theorem two_vertex_connected_open_ear_decomposition
    [Finite V] {G : SimpleGraph V} :
    G.IsKConnected 2 ↔ G.HasOpenEarDecomposition := by
    sorry

theorem two_edge_connected_ear_decompostion
    [Finite V] {G : SimpleGraph V}:
    G.IsEdgeConnected 2 ↔ G.HasEarDecomposition := by
    sorry

theorem factor_critical_odd_ear_decomposition
    [Finite V] {G : SimpleGraph V}:
    G.IsFactorCritical ↔ G.HasOddEarDecomposition := by
    sorry
