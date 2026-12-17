import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ClosedIdealClass
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.BumpFunctions
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}
namespace WallJoining

theorem isSaturated_biUnion {ι} {i} (t : Finset ι) (K : ι → Set (G.L i)) (h : ∀ l, IsSaturated (K l)) : IsSaturated (⋃ l ∈ t, K l) :=
  ⟨t.isCompact_biUnion fun l _ => (h l).1, fun w hw => by
    obtain ⟨l, hl, hw⟩ := mem_iUnion₂.1 hw
    exact ((h l).2 w hw).trans (subset_biUnion_of_mem (u := K) hl)⟩

theorem exists_model_of_joinAcrossWall_zero {k} (hJ : G.JoinAcrossWall 0 k) {K : Set (G.L 0)} (hK : IsSaturated K) (hW : HasWalls K k) (ψ : G.QFunction 0) {x y : ℝ}
    (J : G.LogFunctionIndex 0) (s t : G.Str 0) (hxy : x < y) (hs : sublevelSet K ψ y ⊆ G.See s (G.mul J (G.mul ψ.num ψ.den)))
    (ht : superlevelSet K ψ x ⊆ G.See t (G.mul J (G.mul ψ.num ψ.den))) :
    ∃ (x' : ℝ) (r : G.Str 0), x < x' ∧ x' < y ∧ superlevelSet K ψ x ⊆ G.See r J ∧ sublevelSet K ψ x' ⊆ qFunctionSeenLocus s ψ ∧
      superlevelSet K ψ x ⊆ qFunctionSeenLocus r ψ ∧ superlevelSet (sublevelSet K ψ x') ψ x ⊆ equivalenceLocus s r := by
  obtain ⟨x', y', r, h1, h2, h3, h4, h5, -, -⟩ := hJ K hK hW
    ⟨fun _ => -2/3, fun _ => -1/3, fun _ => by norm_num⟩ ψ x y J s t hxy hs ht (empty_subset _)
  exact ⟨x', r, h1, h2.trans h3, fun w hw => (mem_seenLocus_mul_iff.1 (h4 hw)).1,
    fun w hw => mem_seenLocus_mul_iff.1 (mem_seenLocus_mul_iff.1 (hs ⟨hw.1, hw.2.trans (h2.trans h3).le⟩)).2,
    fun w hw => mem_seenLocus_mul_iff.1 (mem_seenLocus_mul_iff.1 (h4 hw)).2, fun w hw => equivalenceLocus.symm (h5 hw)⟩

theorem subset_seenLocus_of_subset_equivalenceLocus {K : Set (G.L 0)} {ψ : G.QFunction 0} {x x' : ℝ} {J} {s r r' : G.Str 0} (h : x < x')
    (hs : sublevelSet K ψ x' ⊆ G.See s J) (hr : superlevelSet K ψ x ⊆ G.See r J) (h1 : sublevelSet K ψ x' ⊆ equivalenceLocus r' s)
    (h2 : superlevelSet K ψ x ⊆ equivalenceLocus r' r) : K ⊆ G.See r' J := fun w hw => by
  rcases le_total (ψ.log w) x' with h' | h'
  · exact equivalenceLocus.mem_seenLocus (h1 ⟨hw, h'⟩) (hs ⟨hw, h'⟩)
  · exact equivalenceLocus.mem_seenLocus (h2 ⟨hw, h.le.trans h'⟩) (hr ⟨hw, h.le.trans h'⟩)

theorem exists_subset_seenLocus_of_subset_seenLocus_one {i} (hP : G.ResolutionFamilyProperty i) {K : Set (G.L i)} (hK : IsSaturated K) {s : G.Str i}
    (hs : K ⊆ G.See s (G.one i)) (J) : ∃ t : G.Str i, K ⊆ G.See t J := by
  obtain ⟨t, -, h, -⟩ := hP 0 K Fin.elim0 (QFunction.one G i) 0 1 J s Fin.elim0 hK (fun l => l.elim0) one_pos
    (fun w hw => mem_qFunctionSeenLocus_one (hs hw)) (fun l => l.elim0) (fun l => l.elim0)
  exact ⟨t, h.1⟩

theorem idealsResolvedOnWalls_of_joinAcrossWall (hB : G.HasSeparatingQFunction) (hG : G.GluingProperty) (hC : G.HasChartsAtIrrationalPoints) (hP : G.ResolutionFamilyProperty 0) {k} (hk : 1 ≤ k) (hJ : G.JoinAcrossWall 0 k) : G.IdealsResolvedOnWalls k := by
  classical
  intro K hK hW
  have hirr : ∀ w ∈ K, ∃ φ : G.QFunction 0, Irrational (φ.log w) := by
    obtain ⟨φ, c, h1, h2⟩ := hW
    intro w hw
    refine ⟨φ ⟨0, hk⟩, ?_⟩
    rw [h1 _ w hw]
    rintro ⟨q, hq⟩
    have hne : (Fin.succ ⟨0, hk⟩ : Fin (k + 1)) ∉ ({0} : Set (Fin (k + 1))) := Fin.succ_ne_zero _
    refine h2.notMem_span_image hne ?_
    rw [Set.image_singleton, Submodule.mem_span_singleton]
    exact ⟨q, by rw [Fin.cons_zero, Fin.cons_succ, Rat.smul_def, mul_one]; exact hq⟩
  have hC' : ∀ w, ∃ s : G.Str 0, w ∈ K → levelClass w ⊆ G.See s (G.one 0) := fun w => by
    by_cases hw : w ∈ K
    · obtain ⟨s, hs⟩ := hC w (G.one 0) (hirr w hw); exact ⟨s, fun _ => hs⟩
    · exact ⟨(G.str_ne 0).some, fun h => absurd h hw⟩
  choose s hs using hC'
  have hB' : ∀ w, ∃ β : G.QFunction 0, (∀ w' ∈ levelClass w, β.log w' < 0) ∧
      (w ∈ K → ∀ w', β.log w' ≤ 0 → w' ∈ G.See (s w) (G.one 0)) := fun w => by
    by_cases hw : w ∈ K
    · obtain ⟨β, h1, h2⟩ := hB w _ (G.see_open (s w) _) (hs w hw); exact ⟨β, h1, fun _ => h2⟩
    · obtain ⟨β, h1, -⟩ := hB w univ isOpen_univ (subset_univ _); exact ⟨β, h1, fun h => absurd h hw⟩
  choose β hβ1 hβ2 using hB'
  have hneg : ∀ w, (β w).log w < 0 := fun w => hβ1 w w (mem_levelClass_self w)
  have key : ∀ t : Finset (G.L 0), (∀ v ∈ t, v ∈ K) → ∀ J, ∃ r : G.Str 0,
      (⋃ v ∈ t, sublevelSet K (β v) ((β v).log v / 2)) ⊆ G.See r J := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ J => ⟨(G.str_ne 0).some, by simp⟩
    | insert v t hv ih =>
      intro htK J
      replace ih := ih fun x hx => htK x (Finset.mem_insert_of_mem hx)
      have hsat := isSaturated_biUnion (insert v t) _ fun v => hK.sublevelSet (β v) ((β v).log v / 2)
      have hsub : (⋃ l ∈ insert v t, sublevelSet K (β l) ((β l).log l / 2)) ⊆ K := iUnion₂_subset fun _ _ _ h => h.1
      set K' := ⋃ l ∈ insert v t, sublevelSet K (β l) ((β l).log l / 2) with hK'
      obtain ⟨r₀, hr₀⟩ := ih (G.mul J (G.mul (β v).num (β v).den))
      obtain ⟨s', hs'⟩ := exists_subset_seenLocus_of_subset_seenLocus_one hP (hsat.sublevelSet (β v) 0) (fun w hw => hβ2 v (htK v (Finset.mem_insert_self v t)) w hw.2)
        (G.mul J (G.mul (β v).num (β v).den))
      have := hneg v
      obtain ⟨x', r, h1, h2, h3, h4, h5, h6⟩ := exists_model_of_joinAcrossWall_zero hJ hsat (hW.mono hsub) (β v) (x := (β v).log v / 4) (y := 0)
        J s' r₀ (by linarith) hs' (fun w hw => by
          have h := hw.1
          rw [hK', Finset.set_biUnion_insert] at h
          rcases h with h | h
          · have h1 := h.2
            have h2 := hw.2
            linarith
          · exact hr₀ h)
      obtain ⟨r', g1, g2⟩ := hG 0 K' (β v) _ _ s' r hsat.1 h1 h4 h5 h6
      exact ⟨r', subset_seenLocus_of_subset_equivalenceLocus h1 (fun w hw => (mem_seenLocus_mul_iff.1 (hs' ⟨hw.1, hw.2.trans h2.le⟩)).1) h3 g1 g2⟩
  obtain ⟨t, htK, ht⟩ := hK.1.elim_nhds_subcover (fun v => {w | (β v).log w < (β v).log v / 2}) fun v _ =>
    (isOpen_lt (β v).continuous_log continuous_const).mem_nhds (show (β v).log v < (β v).log v / 2 by linarith only [hneg v])
  intro J
  obtain ⟨r, hr⟩ := key t htK J
  refine ⟨r, fun w hw => hr ?_⟩
  obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 (ht hw)
  exact mem_iUnion₂.2 ⟨v, hv, hw, le_of_lt h⟩

theorem idealsResolvedOnWallsRelative_of_idealsResolvedOnWalls (hG : G.GluingProperty) (hGS : G.StrongGluingProperty) {k} (hE : G.IdealsResolvedOnWalls k) (hJ : G.JoinAcrossWall 0 k) : G.IdealsResolvedOnWallsRelative k := by
  intro K hK hW J ψ a' a s₀ ha hs
  obtain ⟨t, ht⟩ := hE _ (hK.superlevelSet ψ a') (hW.mono fun _ h => h.1) (G.mul J (G.mul ψ.num ψ.den))
  obtain ⟨x', r, h1, h2, h3, h4, h5, h6⟩ := exists_model_of_joinAcrossWall_zero hJ hK hW ψ J s₀ t ha
    (fun w hw => mem_seenLocus_mul_iff.2 ⟨(hs hw).1, mem_seenLocus_mul_iff.2 (hs hw).2⟩) ht
  have hs' : sublevelSet K ψ x' ⊆ G.See s₀ J := fun w hw => (hs ⟨hw.1, hw.2.trans h2.le⟩).1
  refine ⟨?_, fun q hq hp => ?_⟩
  · obtain ⟨r', g1, g2⟩ := hG 0 K ψ _ _ s₀ r hK.1 h1 h4 h5 h6
    exact ⟨r', subset_seenLocus_of_subset_equivalenceLocus h1 hs' h3 g1 g2, fun w hw => g1 ⟨hw.1, hw.2.trans h1.le⟩⟩
  · obtain ⟨r', g1, g2, g3⟩ := hGS K ψ _ _ s₀ r q hK.1 h1 h4 h5 h6 hq hp
    exact ⟨r', subset_seenLocus_of_subset_equivalenceLocus h1 hs' h3 g1 g2, fun w hw => g1 ⟨hw.1, hw.2.trans h1.le⟩, g3⟩

theorem idealsResolvedOfJoin_of_hasBumpFunctions (hB : G.HasSeparatingQFunction) : G.IdealsResolvedOfJoin := fun hG hGS hC hP _ hk hJ =>
  ⟨idealsResolvedOnWalls_of_joinAcrossWall hB hG hC hP hk hJ, idealsResolvedOnWallsRelative_of_idealsResolvedOnWalls hG hGS (idealsResolvedOnWalls_of_joinAcrossWall hB hG hC hP hk hJ) hJ⟩
end WallJoining

theorem idealsResolvedOfJoin (G : ValuationSpaceTower) : G.IdealsResolvedOfJoin := WallJoining.idealsResolvedOfJoin_of_hasBumpFunctions (bumpFunctionsExist G)
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
