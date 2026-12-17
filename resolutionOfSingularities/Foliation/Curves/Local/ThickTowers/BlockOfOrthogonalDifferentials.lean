import Foliation.Curves.Local.ThickTowers.CyclicRelation

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

theorem image_seq_fin_lt (seq : ℕ → Ω) {n : ℕ} (i : Fin n) :
    (fun j : Fin n => seq j) '' {s | s < i} = seq '' {s : ℕ | s < (i : ℕ)} := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, by have := i.isLt; simp at hs; omega⟩, hs, rfl⟩

theorem range_seq_fin (seq : ℕ → Ω) (n : ℕ) :
    Set.range (fun j : Fin n => seq j) = seq '' {s : ℕ | s < n} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s, s.isLt, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩

theorem algebraicIndependent_fin_of_indepOn {M : IntermediateField k Ω} (seq : ℕ → Ω) {n : ℕ}
    (h : AlgebraicIndepOn M seq {i | i < n}) : AlgebraicIndependent M (fun j : Fin n => seq j) :=
  h.comp (fun j : Fin n => (⟨j, j.isLt⟩ : {i | i < n})) (fun a b hab => by
    simp only [Subtype.mk.injEq] at hab; exact Fin.ext hab)

theorem relAlgClosureAdjoin_empty {M : IntermediateField k Ω} (hM : relAlgClosure M = M) : relAlgClosureAdjoin M ∅ = M := by
  unfold relAlgClosureAdjoin
  rw [Set.union_empty]
  have : IntermediateField.adjoin k (M : Set Ω) = M := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
    · exact IntermediateField.subset_adjoin _ _
  rw [this, hM]

theorem transcendental_adjoin_of_br_ne_top {M : IntermediateField k Ω} (S : Set Ω) {a : Ω}
    (h : breadth (relAlgClosureAdjoin M S) a ≠ ⊤) : Transcendental (Algebra.adjoin M S) a := by
  intro halg
  apply h
  apply br_eq_top_of_mem
  set E := IntermediateField.adjoin k ((M : Set Ω) ∪ S) with hE
  have hsub : ∀ x ∈ Algebra.adjoin M S, x ∈ E := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    | algebraMap r => exact IntermediateField.subset_adjoin _ _ (Or.inl r.2)
    | add x y _ _ hx hy => exact E.add_mem hx hy
    | mul x y _ _ hx hy => exact E.mul_mem hx hy
  letI : Algebra (Algebra.adjoin M S) E :=
    (RingHom.mk' ⟨⟨fun x => (⟨x.1, hsub x.1 x.2⟩ : E), by ext; rfl⟩, by intro x y; ext; rfl⟩
      (by intro x y; ext; rfl)).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin M S) E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap (Algebra.adjoin M S) E) := by
    intro x y hxy
    have := congrArg (fun z : E => (z : Ω)) hxy
    exact Subtype.ext this
  have h2 : IsAlgebraic E a := halg.extendScalars hinj
  unfold relAlgClosureAdjoin
  rw [mem_relAlgClosure_iff]
  exact h2.isIntegral

theorem differentialVal_eq_iSup_restrictForm {F : MonomialFrame K} (hO : DifferentialFormFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
    (hTh : T.IsThick F) {j j' : ℕ} (hjj' : j ≤ j') (hj' : j' ≤ T.numBlocks) (ω' : BoundedDifferentials (T.stageField F j')) :
    differentialVal (T.stageField F j') ω' = ⨆ (ω : BoundedDifferentials (T.stageField F j)) (_ : restrictForm (T.stageField F j) (T.stageField F j') ω = ω'),
                   differentialVal (T.stageField F j) ω := by
  obtain ⟨hle, -, -, hsup⟩ := hO.restrictForm_surjective_facts T hT hTh j j' hjj' hj'
  rw [hsup ω', restrictForm_eq_dualMap hle]

theorem br_relAlgClosureAdjoin_prefix_eq_of_orth {F : MonomialFrame K} (hO : DifferentialFormFacts K F) {M : IntermediateField k Ω} {T : BlockTower Ω}
    (hT : T.IsBlockTower F) (hTh : T.IsThick F) (hTM : T.stageField F T.numBlocks = M)
    {q : ℕ} (seq : ℕ → Ω) (lam : ℕ → ℝ) (hseqK : ∀ i, seq i ∈ algClosureInCompletion K)
    (horth : IsValuationOrthogonal M (fun i : Fin q => boundedDifferential M (seq i)))
    (hv : ∀ i < q, differentialVal M (boundedDifferential M (seq i)) = lam i)
    {t : ℕ} (ht : 0 < t) (htq : t < q)
    (hind : AlgebraicIndepOn M seq {i | i < t})
    (hbr : ∀ i < t, breadth (relAlgClosureAdjoin M (seq '' {s | s < i})) (seq i) = lam i) :
    breadth (relAlgClosureAdjoin M (seq '' {s | s < t})) (seq t) = lam t := by
  classical
  have hMmem : IsThickTowerMember F M := ⟨T, hT, hTh, T.numBlocks, le_rfl, hTM⟩
  have hbrM : ∀ i < q, breadth M (seq i) = lam i := fun i hi => by
    rw [← hO.differentialVal_boundedDifferential_eq_breadth M hMmem, hv i hi]
  let z : Fin t → Ω := fun i => seq i
  have hblk : IsBreadthBlock K (T.stageField F T.numBlocks) z := by
    rw [hTM]
    refine ⟨ht, fun i => hseqK i, algebraicIndependent_fin_of_indepOn seq hind, fun i => ?_⟩
    show breadth M (seq i) = breadth (relAlgClosureAdjoin M ((fun j : Fin t => seq j) '' {s | s < i})) (seq i)
    rw [image_seq_fin_lt seq i, hbr i i.isLt]
    exact hbrM i (by omega)
  have hT' : (T.snoc z).IsBlockTower F := (T.isTower_snoc_iff z F).2 ⟨hT, hblk⟩
  have hTh' : (T.snoc z).IsThick F := thick_snoc T z hTh (fun i => by
    rw [hTM]; show breadth M (seq i) ≠ ⊤; rw [hbrM i (by omega)]; exact EReal.coe_ne_top _)
  set Mt := relAlgClosureAdjoin M (seq '' {s | s < t}) with hMt
  have hL1 : (T.snoc z).stageField F T.numBlocks = M := by rw [T.L_snoc_of_le z F T.numBlocks le_rfl, hTM]
  have hL2 : (T.snoc z).stageField F (T.numBlocks + 1) = Mt := by
    rw [T.L_snoc_succ, hTM, hMt, ← range_seq_fin]
  have hMtmem : IsThickTowerMember F Mt := ⟨T.snoc z, hT', hTh', T.numBlocks + 1, le_rfl, hL2⟩
  have hpair : IsThickTowerPair F M Mt := ⟨T.snoc z, hT', hTh', T.numBlocks, T.numBlocks + 1, by omega, le_rfl, hL1, hL2⟩
  have hMMt : M ≤ Mt := le_relAlgClosureAdjoin _ _
  have hsup := differentialVal_eq_iSup_restrictForm hO hT' hTh' (j := T.numBlocks) (j' := T.numBlocks + 1) (by omega) le_rfl
  rw [hL1, hL2] at hsup
  have hupper : differentialVal Mt (boundedDifferential Mt (seq t)) ≤ lam t := by
    rw [hsup]
    refine iSup₂_le fun ω hω => ?_
    have hk : ω - boundedDifferential M (seq t) ∈ spanDifferentials M Mt := by
      rw [← (restrictForm_surjective_ker_eq_spanDifferentials hO hpair).2.1, LinearMap.mem_ker, map_sub, hω, restrictForm_boundedDifferential hMMt, sub_self]
    have hspan : spanDifferentials M Mt ≤
        Submodule.span Ω (Set.range (fun i : Fin t => boundedDifferential M (seq i))) := by
      unfold spanDifferentials
      rw [Submodule.span_le]
      rintro _ ⟨h, hh, rfl⟩
      have := hO.boundedDifferential_mem_span_of_mem_relAlgClosureAdjoin M M (seq '' {s | s < t}) h hh
      refine (Submodule.span_le.mpr ?_) this
      rintro _ ⟨a, ha | ⟨s, hs, rfl⟩, rfl⟩
      · rw [SetLike.mem_coe, boundedDifferential_eq_zero_of_mem ha]; exact zero_mem _
      · exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hspan hk)
    let H' : ℕ → Ω := fun i => if i = t then 1 else if h : i < t then c ⟨i, h⟩ else 0
    have hHt : H' t = 1 := by simp [H']
    have hHi : ∀ i : Fin t, H' i = c i := fun i => by
      simp only [H']; rw [if_neg (Nat.ne_of_lt i.isLt), dif_pos i.isLt]
    have hsum : ∑ i : Fin q, H' i • boundedDifferential M (seq i) = ω := by
      rw [Fin.sum_univ_eq_sum_range (fun i => H' i • boundedDifferential M (seq i)) q]
      rw [← Finset.sum_subset (s₁ := Finset.range (t + 1)) (s₂ := Finset.range q) (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega) (by
        intro i hi hni
        simp only [Finset.mem_range] at hi hni
        have h1 : ¬ (i = t) := by omega
        have h2 : ¬ (i < t) := by omega
        simp [H', h1, h2])]
      rw [Finset.sum_range_succ, hHt, one_smul]
      have e1 : ∑ x ∈ Finset.range t, H' x • boundedDifferential M (seq x) = ∑ i : Fin t, c i • boundedDifferential M (seq i) := by
        rw [← Fin.sum_univ_eq_sum_range (fun x => H' x • boundedDifferential M (seq x)) t]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hHi i]
      rw [e1, hc]; abel
    have hv' := horth (fun i => H' i)
    rw [hsum] at hv'
    rw [hv']
    refine iInf_le_of_le ⟨t, htq⟩ ?_
    show addVal (H' t) + differentialVal M (boundedDifferential M (seq t)) ≤ _
    rw [hHt, nu_eq_neg_log_norm one_ne_zero, hv t htq]
    simp [addValReal]
  have hlower : (lam t : EReal) ≤ differentialVal Mt (boundedDifferential Mt (seq t)) := by
    have := (restrictForm_surjective_ker_eq_spanDifferentials hO hpair).2.2 (boundedDifferential M (seq t))
    rw [restrictForm_boundedDifferential hMMt, hv t htq] at this
    exact this
  rw [← hO.differentialVal_boundedDifferential_eq_breadth Mt hMtmem]
  exact le_antisymm hupper hlower

theorem isBreadthBlock_and_br_eq_of_orth_boundedDifferential {F : MonomialFrame K} (hO : DifferentialFormFacts K F) {M : IntermediateField k Ω} {T : BlockTower Ω}
    (hT : T.IsBlockTower F) (hTh : T.IsThick F) (hTM : T.stageField F T.numBlocks = M) (hbase : relAlgClosure M = M)
    {q : ℕ} (hq : 0 < q) (seq : ℕ → Ω) (lam : ℕ → ℝ) (hseqK : ∀ i, seq i ∈ algClosureInCompletion K)
    (horth : IsValuationOrthogonal M (fun i : Fin q => boundedDifferential M (seq i)))
    (hv : ∀ i < q, differentialVal M (boundedDifferential M (seq i)) = lam i) :
    IsBreadthBlock K M (fun i : Fin q => seq i) ∧ ∀ i < q, breadth M (seq i) = lam i := by
  have hMmem : IsThickTowerMember F M := ⟨T, hT, hTh, T.numBlocks, le_rfl, hTM⟩
  have hbrM : ∀ i < q, breadth M (seq i) = lam i := fun i hi => by
    rw [← hO.differentialVal_boundedDifferential_eq_breadth M hMmem, hv i hi]
  have key : ∀ t ≤ q, AlgebraicIndepOn M seq {i | i < t} ∧
      ∀ i < t, breadth (relAlgClosureAdjoin M (seq '' {s | s < i})) (seq i) = lam i := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      haveI : IsEmpty {i : ℕ | i < 0} := ⟨fun ⟨i, hi⟩ => Nat.not_lt_zero i hi⟩
      exact algebraicIndependent_empty_type
    | succ t ih =>
      intro ht
      obtain ⟨hind, hbr⟩ := ih (by omega)
      have hbt : breadth (relAlgClosureAdjoin M (seq '' {s | s < t})) (seq t) = lam t := by
        rcases Nat.eq_zero_or_pos t with h0 | hpos
        · subst h0
          have : seq '' {s : ℕ | s < 0} = ∅ := by ext; simp
          rw [this, relAlgClosureAdjoin_empty hbase]; exact hbrM 0 hq
        · exact br_relAlgClosureAdjoin_prefix_eq_of_orth hO hT hTh hTM seq lam hseqK horth hv hpos (by omega) hind hbr
      refine ⟨?_, fun i hi => ?_⟩
      · have hset : {i : ℕ | i < t + 1} = insert t {i | i < t} := by
          ext i; simp only [Set.mem_setOf_eq, Set.mem_insert_iff]; omega
        rw [hset]
        exact hind.insert (transcendental_adjoin_of_br_ne_top _ (by rw [hbt]; exact EReal.coe_ne_top _))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact hbr i h
        · subst h; exact hbt
  obtain ⟨hind, hbr⟩ := key q le_rfl
  refine ⟨⟨hq, fun i => hseqK i, algebraicIndependent_fin_of_indepOn seq hind, fun i => ?_⟩, hbrM⟩
  rw [image_seq_fin_lt seq i, hbr i i.isLt, hbrM i i.isLt]

end

end

end Foliation.Curves.Local.ThickTowers
