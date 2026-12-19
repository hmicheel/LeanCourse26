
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
          ext x
          aesop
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
        classical
        have h1 : p.toSubgraph.edgeSet = ↑p.edges.toFinset := by
          ext e
          simp
        rw [h1, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hp_path.isTrail.edges_nodup]
      have hvs : p.toSubgraph.verts.ncard = p.support.length := by
        classical
        have h1 : p.toSubgraph.verts = ↑p.support.toFinset := by
          ext x
          simp [SimpleGraph.Walk.verts_toSubgraph]
        rw [h1, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hp_path.support_nodup]
      rw [hes, hvs]
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_edges]

      have hpos : 0 < p.length := by
        cases p with
        | nil => exact (huv rfl).elim
        | cons _ _ => simp

      omega
    | inr hcircuit =>
      obtain ⟨u, c, hc_cycle, hP, huH, hmeet⟩ := hcircuit
      rw [<- Set.sdiff_self_inter]
      have hinter: P.verts ∩ H.verts = {u} := by
        ext x
        aesop
      rw [hinter]
      have hu_sub : {u} ⊆ P.verts := by aesop
      rw [Set.ncard_sdiff hu_sub]
      simp
      rw [<- Set.sdiff_self_inter]
      have hdisj : H.edgeSet ∩ P.edgeSet = ∅ :=
        IsCircuitEar.edgeDisjoint ⟨u, c, hc_cycle, hP, huH, hmeet⟩
      rw [Set.inter_comm, hdisj]
      simp
      subst hP
      have h2:  c.toSubgraph.verts.ncard = c.toSubgraph.edgeSet.ncard := by
        classical
        have hverts : (c.toSubgraph).verts.ncard = c.length := by
          have hset : (c.toSubgraph).verts = (c.support.tail.toFinset : Set V) := by
            ext v
            simp only [Walk.mem_verts_toSubgraph, Finset.mem_coe, List.mem_toFinset]
            cases hc : c with
            | nil => exact absurd hc hc_cycle.ne_nil
            | @cons _ w _ hadj p =>
              simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
              aesop
          rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc_cycle.support_nodup]
          simp [Walk.length_support]
        have hedges : (c.toSubgraph).edgeSet.ncard = c.length := by
          have hset : (c.toSubgraph).edgeSet = (c.edges.toFinset : Set (Sym2 V)) := by
            aesop
          rw [hset, Set.ncard_coe_finset,
           List.toFinset_card_of_nodup hc_cycle.isTrail.edges_nodup, Walk.length_edges]
        exact hverts.trans hedges.symm
      rw [← h2]
      have hpos : 0 < c.toSubgraph.verts.ncard := by
        have hu : u ∈ c.toSubgraph.verts := hu_sub (by simp)
        by_contra h0
        rw [Nat.not_lt, Nat.le_zero] at h0
        have hempty : c.toSubgraph.verts = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
        rw [hempty] at hu
        exact Set.notMem_empty u hu
      omega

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
