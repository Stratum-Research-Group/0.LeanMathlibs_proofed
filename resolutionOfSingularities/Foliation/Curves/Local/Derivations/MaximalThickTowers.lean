import Foliation.Curves.Local.ThickTowers.TowerTruncation
import Foliation.Curves.Local.Derivations.DenseMaximalThickTower

universe u

namespace Foliation.Curves.Local.Derivations
open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}

def ExtendsBySingletons (K : IntermediateField k Ω) (T T' : BlockTower Ω) : Prop :=
  T.numBlocks ≤ T'.numBlocks ∧
    (∀ (j : Fin T'.numBlocks) (hj : j.val < T.numBlocks), T'.blockLen j = T.blockLen ⟨j, hj⟩ ∧
      ∀ (t : Fin (T'.blockLen j)) (t' : Fin (T.blockLen ⟨j, hj⟩)), t.val = t'.val → T'.generator j t = T.generator ⟨j, hj⟩ t') ∧
    ∀ j : Fin T'.numBlocks, T.numBlocks ≤ j.val → T'.blockLen j = 1 ∧ ∀ t, T'.generator j t ∈ K

theorem extendsBySingletons_refl (T : BlockTower Ω) : ExtendsBySingletons K T T :=
  ⟨le_rfl, fun _ _ => ⟨rfl, fun _ _ htt => congrArg _ (Fin.ext htt)⟩,
    fun j hj => absurd j.isLt (not_lt.2 hj)⟩

theorem extendsBySingletons_trans {T T' T'' : BlockTower Ω} (h1 : ExtendsBySingletons K T T') (h2 : ExtendsBySingletons K T' T'') :
    ExtendsBySingletons K T T'' := by
  obtain ⟨hJ1, hp1, hn1⟩ := h1
  obtain ⟨hJ2, hp2, hn2⟩ := h2
  refine ⟨hJ1.trans hJ2, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j.val < T'.numBlocks := lt_of_lt_of_le hj hJ1
    obtain ⟨hq2, hy2⟩ := hp2 j hj'
    obtain ⟨hq1, hy1⟩ := hp1 ⟨j, hj'⟩ hj
    refine ⟨hq2.trans hq1, fun t t' htt => ?_⟩
    have hlt : t.val < T'.blockLen ⟨j, hj'⟩ := by rw [← hq2]; exact t.isLt
    rw [hy2 t ⟨t.val, hlt⟩ rfl, hy1 ⟨t.val, hlt⟩ t' htt]
  · by_cases hj' : j.val < T'.numBlocks
    · obtain ⟨hq2, hy2⟩ := hp2 j hj'
      obtain ⟨hq1, hy1⟩ := hn1 ⟨j, hj'⟩ hj
      refine ⟨hq2.trans hq1, fun t => ?_⟩
      have hlt : t.val < T'.blockLen ⟨j, hj'⟩ := by rw [← hq2]; exact t.isLt
      rw [hy2 t ⟨t.val, hlt⟩ rfl]; exact hy1 _
    · exact hn2 j (not_lt.1 hj')

theorem extendsBySingletons_snoc (T : BlockTower Ω) (s : Ω) (hs : s ∈ K) :
    ExtendsBySingletons K T (T.snoc (fun _ : Fin 1 => s)) := by
  refine ⟨Nat.le_succ _, fun j hj => ⟨?_, fun t t' htt => ?_⟩, fun j hj => ⟨?_, fun t => ?_⟩⟩
  · simp only [BlockTower.snoc, hj, dite_true]
  · simp only [BlockTower.snoc, hj, dite_true]
    exact congrArg _ (Fin.ext htt)
  · have hj' : ¬ (j : ℕ) < T.numBlocks := not_lt.2 hj
    simp only [BlockTower.snoc, hj', dite_false]
  · have hj' : ¬ (j : ℕ) < T.numBlocks := not_lt.2 hj
    simp only [BlockTower.snoc, hj', dite_false]
    exact hs

theorem L_eq_of_extendsBySingletons (F : MonomialFrame K) {T T' : BlockTower Ω} (h : ExtendsBySingletons K T T') :
    ∀ j, j ≤ T.numBlocks → T'.stageField F j = T.stageField F j
  | 0, _ => rfl
  | j + 1, hj => by
    have hjT : j < T.numBlocks := hj
    have hjT' : j < T'.numBlocks := lt_of_lt_of_le hjT h.1
    rw [T'.L_succ_of_lt F hjT', T.L_succ_of_lt F hjT, L_eq_of_extendsBySingletons F h j hjT.le]
    obtain ⟨hq, hy⟩ := h.2.1 ⟨j, hjT'⟩ hjT
    congr 1
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t.val, by rw [← hq]; exact t.isLt⟩, (hy t _ rfl).symm⟩
    · rintro ⟨t', rfl⟩
      exact ⟨⟨t'.val, by rw [hq]; exact t'.isLt⟩, hy _ t' rfl⟩

theorem br_mono_field {L L' : IntermediateField k Ω} (h : L ≤ L') (z : Ω) : breadth L z ≤ breadth L' z :=
  iSup_le fun a => le_iSup_of_le (⟨a, h a.2⟩ : L') le_rfl

theorem br_eq_top_of_mem (L : IntermediateField k Ω) {z : Ω} (hz : z ∈ L) : breadth L z = ⊤ :=
  top_le_iff.1 (le_trans (by rw [sub_self, nu_zero'])
    (le_iSup (fun a : L => addVal (z - (a : Ω))) ⟨z, hz⟩))

theorem isBreadthBlock_singleton_of_br_ne_top (L : IntermediateField k Ω) (hLalg : relAlgClosure L = L) (s : Ω)
    (hsKa : s ∈ algClosureInCompletion K) (hs : breadth L s ≠ ⊤) : IsBreadthBlock K L (fun _ : Fin 1 => s) := by
  refine ⟨Nat.one_pos, fun _ => hsKa, ?_, fun t => ?_⟩
  · rw [algebraicIndependent_unique_type_iff]
    intro halg
    have hsL : s ∈ L := by rw [← hLalg, mem_relAlgClosure_iff]; exact halg.isIntegral
    exact hs (br_eq_top_of_mem L hsL)
  · have he : (fun _ : Fin 1 => s) '' {s' | s' < t} = ∅ := by
      rw [Set.image_eq_empty]
      ext s'
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_of_eq (Subsingleton.elim _ _)
    rw [he]
    have hc : relAlgClosureAdjoin L ∅ = L := by
      unfold relAlgClosureAdjoin
      rw [Set.union_empty, IntermediateField.adjoin_self]
      exact hLalg
    rw [hc]

theorem exists_maxThick_extendsBySingletons {F : MonomialFrame K} (h : IsStandardFramedSetup K F) : ∀ T : BlockTower Ω, T.IsBlockTower F → T.IsThick F →
    ∃ T' : BlockTower Ω, T'.IsMaximalThick F ∧ ExtendsBySingletons K T T' := by
  obtain ⟨⟨_, hU, hS⟩, _⟩ := h
  haveI := hU
  classical
  obtain ⟨S, hSK⟩ := hS.fg
  suffices H : ∀ n, ∀ T : BlockTower Ω, T.IsBlockTower F → T.IsThick F →
      (S.filter (fun s => breadth (T.stageField F T.numBlocks) s ≠ ⊤)).card = n →
        ∃ T' : BlockTower Ω, T'.IsMaximalThick F ∧ ExtendsBySingletons K T T' from
    fun T hT hth => H _ T hT hth rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih T hT hth hn
  by_cases hex : ∃ s ∈ S, breadth (T.stageField F T.numBlocks) s ≠ ⊤
  · obtain ⟨s, hsS, hsb⟩ := hex
    have hsK : s ∈ K := by rw [← hSK]; exact IntermediateField.subset_adjoin k _ hsS
    let z : Fin 1 → Ω := fun _ => s
    have hblk : IsBreadthBlock K (T.stageField F T.numBlocks) z :=
      isBreadthBlock_singleton_of_br_ne_top _ (relAlgClosure_blockTower_field F T _) s (le_relAlgClosure K hsK) hsb
    have hT1 : (T.snoc z).IsBlockTower F := (T.isTower_snoc_iff z F).2 ⟨hT, hblk⟩
    have hth1 : (T.snoc z).IsThick F := BlockTower.thick_snoc F T z hth (fun _ => hsb)
    have hL1 : (T.snoc z).stageField F (T.snoc z).numBlocks = relAlgClosureAdjoin (T.stageField F T.numBlocks) (Set.range z) := T.L_snoc_J z F
    have hle : T.stageField F T.numBlocks ≤ (T.snoc z).stageField F (T.snoc z).numBlocks := hL1 ▸ le_relAlgClosureAdjoin _ _
    have hsmem : s ∈ (T.snoc z).stageField F (T.snoc z).numBlocks := hL1 ▸ subset_relAlgClosureAdjoin _ _ ⟨0, rfl⟩
    have hsub : S.filter (fun s' => breadth ((T.snoc z).stageField F (T.snoc z).numBlocks) s' ≠ ⊤) ⊂
        S.filter (fun s' => breadth (T.stageField F T.numBlocks) s' ≠ ⊤) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨s, Finset.mem_filter.2 ⟨hsS, hsb⟩,
          fun hs' => (Finset.mem_filter.1 hs').2 (br_eq_top_of_mem _ hsmem)⟩
      · intro s' hs'
        rw [Finset.mem_filter] at hs' ⊢
        exact ⟨hs'.1, fun htop => hs'.2 (top_le_iff.1 (htop ▸ br_mono_field hle s'))⟩
    obtain ⟨T', hmax, hext⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) (T.snoc z) hT1 hth1 rfl
    exact ⟨T', hmax, extendsBySingletons_trans (extendsBySingletons_snoc T s hsK) hext⟩
  · push Not at hex
    refine ⟨T, ⟨hT, hth, fun z hz => ?_⟩, extendsBySingletons_refl T⟩
    let C : IntermediateField k Ω :=
      { (T.stageField F T.numBlocks).toSubfield.topologicalClosure with
        algebraMap_mem' := fun c =>
          Subfield.le_topologicalClosure _ ((T.stageField F T.numBlocks).algebraMap_mem c) }
    have hKC : K ≤ C := by
      rw [← hSK, IntermediateField.adjoin_le_iff]
      intro s hs
      exact mem_closure_of_breadth_eq_top _ (hex s hs)
    exact breadth_eq_top_of_mem_closure _ (hKC hz)

theorem exists_maxThick_extending {F : MonomialFrame K} (h : IsStandardFramedSetup K F) (T : BlockTower Ω) (hT : T.IsBlockTower F) (hth : T.IsThick F) :
    ∃ T' : BlockTower Ω, T'.IsMaximalThick F ∧ T.numBlocks ≤ T'.numBlocks ∧
    (∀ (j : Fin T'.numBlocks) (hj : j.val < T.numBlocks), T'.blockLen j = T.blockLen ⟨j, hj⟩ ∧
      ∀ (t : Fin (T'.blockLen j)) (t' : Fin (T.blockLen ⟨j, hj⟩)), t.val = t'.val → T'.generator j t = T.generator ⟨j, hj⟩ t') ∧
    ∀ j : Fin T'.numBlocks, T.numBlocks ≤ j.val → T'.blockLen j = 1 ∧ ∀ t, T'.generator j t ∈ K := by
  obtain ⟨T', hmax, hext⟩ := exists_maxThick_extendsBySingletons h T hT hth
  exact ⟨T', hmax, hext⟩

end Foliation.Curves.Local.Derivations

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

open Derivations in

theorem existsMaxThickTower (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) : ExistsMaxThickTower K F := by
  haveI := h.1.2.1
  refine ⟨?_, ?_, ?_⟩
  · rintro L ⟨T, hT, hth, j, hj, rfl⟩
    obtain ⟨T', hmax, hext⟩ := exists_maxThick_extendsBySingletons h T hT hth
    exact ⟨T', hmax, j, hj.trans hext.1, L_eq_of_extendsBySingletons F hext j hj⟩
  · rintro L ⟨T, hT, hth, j, hj, rfl⟩ x hx hbx
    let T1 := T.trunc j hj
    have hT1 : T1.IsBlockTower F := BlockTower.trunc_isTower F T j hj hT
    have hth1 : T1.IsThick F := BlockTower.trunc_thick F T j hj hth
    have hL1 : T1.stageField F T1.numBlocks = T.stageField F j := BlockTower.trunc_L F T j hj j le_rfl
    let z : Fin 1 → Ω := fun _ => x
    have hbx1 : breadth (T1.stageField F T1.numBlocks) x ≠ ⊤ := by rw [hL1]; exact hbx
    have hblk : IsBreadthBlock K (T1.stageField F T1.numBlocks) z := isBreadthBlock_singleton_of_br_ne_top _ (relAlgClosure_blockTower_field F T1 _) x hx hbx1
    have hT2 : (T1.snoc z).IsBlockTower F := (T1.isTower_snoc_iff z F).2 ⟨hT1, hblk⟩
    have hth2 : (T1.snoc z).IsThick F := BlockTower.thick_snoc F T1 z hth1 (fun _ => hbx1)
    obtain ⟨T', hmax, hext⟩ := exists_maxThick_extendsBySingletons h (T1.snoc z) hT2 hth2
    have hj2 : j < (T1.snoc z).numBlocks := Nat.lt_succ_self j
    have hj' : j < T'.numBlocks := lt_of_lt_of_le hj2 hext.1
    obtain ⟨hq, hy⟩ := hext.2.1 ⟨j, hj'⟩ hj2
    have hnot : ¬ j < T1.numBlocks := lt_irrefl j
    refine ⟨T', hmax, ⟨j, hj'⟩, ?_, ?_, fun t => ?_⟩
    · show T'.stageField F j = T.stageField F j
      rw [L_eq_of_extendsBySingletons F hext j hj2.le, T1.L_snoc_of_le z F j le_rfl]
      exact BlockTower.trunc_L F T j hj j le_rfl
    · rw [hq]
      simp only [BlockTower.snoc, hnot, dite_false]
    · have hlt : t.val < (T1.snoc z).blockLen ⟨j, hj2⟩ := by rw [← hq]; exact t.isLt
      rw [hy t ⟨t.val, hlt⟩ rfl]
      simp only [BlockTower.snoc, hnot, dite_false, z]
  · intro T hT hth j j' hjj' hj'
    obtain ⟨T', hmax, hext⟩ := exists_maxThick_extendsBySingletons h T hT hth
    exact ⟨T', hmax, j, (hjj'.trans hj').trans hext.1, j', hj'.trans hext.1, hjj',
      L_eq_of_extendsBySingletons F hext j (hjj'.trans hj'), L_eq_of_extendsBySingletons F hext j' hj'⟩

end Foliation.Curves.Local.Derivations
