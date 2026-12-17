import Desingularization.CubePatching.ClosedUnderOperations
import Desingularization.CubePatching.BumpFunctions

namespace Desingularization.Patching.UniformizationData
open Set
variable {G : UniformizationData}
namespace SeeingModels

theorem isSaturated_biUnion {ι} {i} (t : Finset ι) (K : ι → Set (G.L i)) (h : ∀ l, IsSaturated (K l)) : IsSaturated (⋃ l ∈ t, K l) :=
  ⟨t.isCompact_biUnion fun l _ => (h l).1, fun w hw => by
    obtain ⟨l, hl, hw⟩ := mem_iUnion₂.1 hw
    exact ((h l).2 w hw).trans (subset_biUnion_of_mem (u := K) hl)⟩

theorem exists_model_superlevel_of_canJoin_zero {k} (hJ : G.CanJoin 0 k) {K : Set (G.L 0)} (hK : IsSaturated K) (hW : HasWalls K k) (ψ : G.QFunction 0) {x y : ℝ}
    (J : G.LogFunctionIndex 0) (s t : G.Str 0) (hxy : x < y) (hs : sublevel K ψ y ⊆ G.See s (G.mul J (G.mul ψ.num ψ.den)))
    (ht : superlevel K ψ x ⊆ G.See t (G.mul J (G.mul ψ.num ψ.den))) :
    ∃ (x' : ℝ) (r : G.Str 0), x < x' ∧ x' < y ∧ superlevel K ψ x ⊆ G.See r J ∧ sublevel K ψ x' ⊆ principalLocusQFunction s ψ ∧
      superlevel K ψ x ⊆ principalLocusQFunction r ψ ∧ superlevel (sublevel K ψ x') ψ x ⊆ equivLocus s r := by
  obtain ⟨x', y', r, h1, h2, h3, h4, h5, -, -⟩ := hJ K hK hW
    ⟨fun _ => -2/3, fun _ => -1/3, fun _ => by norm_num⟩ ψ x y J s t hxy hs ht (empty_subset _)
  exact ⟨x', r, h1, h2.trans h3, fun w hw => (mem_seenLocus_mul_iff.1 (h4 hw)).1,
    fun w hw => mem_seenLocus_mul_iff.1 (mem_seenLocus_mul_iff.1 (hs ⟨hw.1, hw.2.trans (h2.trans h3).le⟩)).2,
    fun w hw => mem_seenLocus_mul_iff.1 (mem_seenLocus_mul_iff.1 (h4 hw)).2, fun w hw => equivLocus.symm (h5 hw)⟩

theorem subset_seenLocus_of_sublevel_superlevel {K : Set (G.L 0)} {ψ : G.QFunction 0} {x x' : ℝ} {J} {s r r' : G.Str 0} (h : x < x')
    (hs : sublevel K ψ x' ⊆ G.See s J) (hr : superlevel K ψ x ⊆ G.See r J) (h1 : sublevel K ψ x' ⊆ equivLocus r' s)
    (h2 : superlevel K ψ x ⊆ equivLocus r' r) : K ⊆ G.See r' J := fun w hw => by
  rcases le_total (ψ.logAbs w) x' with h' | h'
  · exact equivLocus.mem_seenLocus (h1 ⟨hw, h'⟩) (hs ⟨hw, h'⟩)
  · exact equivLocus.mem_seenLocus (h2 ⟨hw, h.le.trans h'⟩) (hr ⟨hw, h.le.trans h'⟩)

theorem exists_model_subset_seenLocus {i} (hP : G.PrincipalizesFamily i) {K : Set (G.L i)} (hK : IsSaturated K) {s : G.Str i}
    (hs : K ⊆ G.See s (G.one i)) (J) : ∃ t : G.Str i, K ⊆ G.See t J := by
  obtain ⟨t, -, h, -⟩ := hP 0 K Fin.elim0 (QFunction.one G i) 0 1 J s Fin.elim0 hK (fun l => l.elim0) one_pos
    (fun w hw => mem_seenLocusFun_one (hs hw)) (fun l => l.elim0) (fun l => l.elim0)
  exact ⟨t, h.1⟩

theorem existsSeeingModel_of_canJoin (hB : G.ExistsBump) (hG : G.CanGlue) (hC : G.HasLocalCharts) (hP : G.PrincipalizesFamily 0) {k} (hJ : G.CanJoin 0 k) : G.ExistsPrincipalizingModel k := by
  classical
  intro K hK hW
  choose s hs using fun w => hC w (G.one 0)
  choose β hβ1 hβ2 using fun w => hB w _ (G.see_open (s w) _) (hs w)
  have hneg : ∀ w, (β w).logAbs w < 0 := fun w => hβ1 w w (mem_levelClass_self w)
  have key : ∀ t : Finset (G.L 0), ∀ J, ∃ r : G.Str 0,
      (⋃ v ∈ t, sublevel K (β v) ((β v).logAbs v / 2)) ⊆ G.See r J := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun J => ⟨(G.str_ne 0).some, by simp⟩
    | insert v t hv ih =>
      intro J
      have hsat := isSaturated_biUnion (insert v t) _ fun v => hK.sublevel (β v) ((β v).logAbs v / 2)
      have hsub : (⋃ l ∈ insert v t, sublevel K (β l) ((β l).logAbs l / 2)) ⊆ K := iUnion₂_subset fun _ _ _ h => h.1
      set K' := ⋃ l ∈ insert v t, sublevel K (β l) ((β l).logAbs l / 2) with hK'
      obtain ⟨r₀, hr₀⟩ := ih (G.mul J (G.mul (β v).num (β v).den))
      obtain ⟨s', hs'⟩ := exists_model_subset_seenLocus hP (hsat.sublevel (β v) 0) (fun w hw => hβ2 v w hw.2)
        (G.mul J (G.mul (β v).num (β v).den))
      have := hneg v
      obtain ⟨x', r, h1, h2, h3, h4, h5, h6⟩ := exists_model_superlevel_of_canJoin_zero hJ hsat (hW.mono hsub) (β v) (x := (β v).logAbs v / 4) (y := 0)
        J s' r₀ (by linarith) hs' (fun w hw => by
          have h := hw.1
          rw [hK', Finset.set_biUnion_insert] at h
          rcases h with h | h
          · have h1 := h.2
            have h2 := hw.2
            linarith
          · exact hr₀ h)
      obtain ⟨r', g1, g2⟩ := hG 0 K' (β v) _ _ s' r hsat.1 h1 h4 h5 h6
      exact ⟨r', subset_seenLocus_of_sublevel_superlevel h1 (fun w hw => (mem_seenLocus_mul_iff.1 (hs' ⟨hw.1, hw.2.trans h2.le⟩)).1) h3 g1 g2⟩
  obtain ⟨t, -, ht⟩ := hK.1.elim_nhds_subcover (fun v => {w | (β v).logAbs w < (β v).logAbs v / 2}) fun v _ =>
    (isOpen_lt (β v).continuous_logAbs continuous_const).mem_nhds (show (β v).logAbs v < (β v).logAbs v / 2 by linarith only [hneg v])
  intro J
  obtain ⟨r, hr⟩ := key t J
  refine ⟨r, fun w hw => hr ?_⟩
  obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 (ht hw)
  exact mem_iUnion₂.2 ⟨v, hv, hw, le_of_lt h⟩

theorem existsSeeingModelRel_of_canJoin (hG : G.CanGlue) (hGS : G.CanGlueStrong) {k} (hE : G.ExistsPrincipalizingModel k) (hJ : G.CanJoin 0 k) : G.ExistsPrincipalizingModelEquivOnSublevel k := by
  intro K hK hW J ψ a' a s₀ ha hs
  obtain ⟨t, ht⟩ := hE _ (hK.superlevel ψ a') (hW.mono fun _ h => h.1) (G.mul J (G.mul ψ.num ψ.den))
  obtain ⟨x', r, h1, h2, h3, h4, h5, h6⟩ := exists_model_superlevel_of_canJoin_zero hJ hK hW ψ J s₀ t ha
    (fun w hw => mem_seenLocus_mul_iff.2 ⟨(hs hw).1, mem_seenLocus_mul_iff.2 (hs hw).2⟩) ht
  have hs' : sublevel K ψ x' ⊆ G.See s₀ J := fun w hw => (hs ⟨hw.1, hw.2.trans h2.le⟩).1
  refine ⟨?_, fun q hq hp => ?_⟩
  · obtain ⟨r', g1, g2⟩ := hG 0 K ψ _ _ s₀ r hK.1 h1 h4 h5 h6
    exact ⟨r', subset_seenLocus_of_sublevel_superlevel h1 hs' h3 g1 g2, fun w hw => g1 ⟨hw.1, hw.2.trans h1.le⟩⟩
  · obtain ⟨r', g1, g2, g3⟩ := hGS K ψ _ _ s₀ r q hK.1 h1 h4 h5 h6 hq hp
    exact ⟨r', subset_seenLocus_of_sublevel_superlevel h1 hs' h3 g1 g2, fun w hw => g1 ⟨hw.1, hw.2.trans h1.le⟩, g3⟩

theorem existsSeeingModelOfJoin_of_existsBump (hB : G.ExistsBump) : G.ExistsPrincipalizingModelOfCanJoin := fun hG hGS hC hP _ hJ =>
  ⟨existsSeeingModel_of_canJoin hB hG hC hP hJ, existsSeeingModelRel_of_canJoin hG hGS (existsSeeingModel_of_canJoin hB hG hC hP hJ) hJ⟩
end SeeingModels

theorem existsSeeingModelOfJoin (G : UniformizationData) : G.ExistsPrincipalizingModelOfCanJoin := SeeingModels.existsSeeingModelOfJoin_of_existsBump (hasBumpFunctions G)
end Desingularization.Patching.UniformizationData
