import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.JoinAtBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Set Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.Patching.UniformizationData.SeenByAllFunctions Desingularization.Patching.UniformizationData.SeeingModels Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
variable {G : Desingularization.Patching.UniformizationData}

theorem exists_subset_seenLocus_of_principalFamilyWithoutLeaves {i} (hP : PrincipalFamilyWithoutLeaves G i) {K : Set (G.L i)} (hK : Desingularization.Patching.UniformizationData.IsSaturated K) {s : G.Str i}
    (hs : K ⊆ G.See s (G.one i)) (J) : ∃ t : G.Str i, K ⊆ G.See t J := by
  obtain ⟨t, h, -, -⟩ := hP K (Desingularization.Patching.UniformizationData.QFunction.one G i) 0 1 J s hK one_pos (fun w hw => Desingularization.Patching.UniformizationData.mem_seenLocusFun_one (hs hw))
  exact ⟨t, h⟩

theorem e_of_join_zero (hB : G.ExistsBump) (hG : G.CanGlue) (hC : G.HasLocalCharts) (hP : PrincipalFamilyWithoutLeaves G 0) {k} (hJ : G.CanJoin 0 k) : G.ExistsPrincipalizingModel k := by
  classical
  intro K hK hW
  choose s hs using fun w => hC w (G.one 0)
  choose β hβ1 hβ2 using fun w => hB w _ (G.see_open (s w) _) (hs w)
  have hneg : ∀ w, (β w).logAbs w < 0 := fun w => hβ1 w w (Desingularization.Patching.UniformizationData.mem_levelClass_self w)
  have key : ∀ t : Finset (G.L 0), ∀ J, ∃ r : G.Str 0,
      (⋃ v ∈ t, Desingularization.Patching.UniformizationData.sublevel K (β v) ((β v).logAbs v / 2)) ⊆ G.See r J := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun J => ⟨(G.str_ne 0).some, by simp⟩
    | insert v t hv ih =>
      intro J
      have hsat := Desingularization.Patching.UniformizationData.SeeingModels.isSaturated_biUnion (insert v t) _ fun v => hK.sublevel (β v) ((β v).logAbs v / 2)
      have hsub : (⋃ l ∈ insert v t, Desingularization.Patching.UniformizationData.sublevel K (β l) ((β l).logAbs l / 2)) ⊆ K := iUnion₂_subset fun _ _ _ h => h.1
      set K' := ⋃ l ∈ insert v t, Desingularization.Patching.UniformizationData.sublevel K (β l) ((β l).logAbs l / 2) with hK'
      obtain ⟨r₀, hr₀⟩ := ih (G.mul J (G.mul (β v).num (β v).den))
      obtain ⟨s', hs'⟩ := exists_subset_seenLocus_of_principalFamilyWithoutLeaves hP (hsat.sublevel (β v) 0) (fun w hw => hβ2 v w hw.2)
        (G.mul J (G.mul (β v).num (β v).den))
      have := hneg v
      obtain ⟨x', r, h1, h2, h3, h4, h5, h6⟩ := Desingularization.Patching.UniformizationData.SeeingModels.exists_model_superlevel_of_canJoin_zero hJ hsat (hW.mono hsub) (β v) (x := (β v).logAbs v / 4) (y := 0)
        J s' r₀ (by linarith) hs' (fun w hw => by
          have h := hw.1
          rw [hK', Finset.set_biUnion_insert] at h
          rcases h with h | h
          · have h1 := h.2
            have h2 := hw.2
            linarith
          · exact hr₀ h)
      obtain ⟨r', g1, g2⟩ := hG 0 K' (β v) _ _ s' r hsat.1 h1 h4 h5 h6
      exact ⟨r', Desingularization.Patching.UniformizationData.SeeingModels.subset_seenLocus_of_sublevel_superlevel h1 (fun w hw => (Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 (hs' ⟨hw.1, hw.2.trans h2.le⟩)).1) h3 g1 g2⟩
  obtain ⟨t, -, ht⟩ := hK.1.elim_nhds_subcover (fun v => {w | (β v).logAbs w < (β v).logAbs v / 2}) fun v _ =>
    (isOpen_lt (β v).continuous_logAbs continuous_const).mem_nhds (show (β v).logAbs v < (β v).logAbs v / 2 by linarith only [hneg v])
  intro J
  obtain ⟨r, hr⟩ := key t J
  refine ⟨r, fun w hw => hr ?_⟩
  obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 (ht hw)
  exact mem_iUnion₂.2 ⟨v, hv, hw, le_of_lt h⟩

theorem join_zero_zero_of_joinDom (hG : G.CanGlue) (hP : PrincipalFamilyWithoutLeaves G 0) (hD : HasJoinAtBase G) : G.CanJoin 0 0 := by
  intro K hK _ B ψ x y J s t hxy hs ht _
  have hs' : Desingularization.Patching.UniformizationData.sublevel K ψ y ⊆ G.See s (G.mul J (G.mul ψ.num ψ.den)) := hs
  have ht' : Desingularization.Patching.UniformizationData.superlevel K ψ x ⊆ G.See t (G.mul J (G.mul ψ.num ψ.den)) := ht
  obtain ⟨y0, y1, y2, y3, h0, h1, h2, h3, h4⟩ : ∃ a b c d : ℝ, x < a ∧ a < b ∧ b < c ∧ c < d ∧ d < y :=
    ⟨x + (y-x)/5, x + 2*(y-x)/5, x + 3*(y-x)/5, x + 4*(y-x)/5,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hJF : ∀ (s0 : G.Str 0) u, u ∈ G.See s0 (G.mul J (G.mul ψ.num ψ.den)) → u ∈ Desingularization.Patching.UniformizationData.principalLocusQFunction s0 ψ :=
    fun s0 u h => Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 (Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 h).2
  have hsf : ∀ (s0 : G.Str 0) u, u ∈ Desingularization.Patching.UniformizationData.principalLocusQFunction s0 ψ → u ∈ Desingularization.Patching.UniformizationData.principalLocusQFunction s0 (⟨ψ.den, ψ.num⟩ : G.QFunction 0) :=
    fun s0 u h => ⟨h.2, h.1⟩
  have hinv : ∀ u, (⟨ψ.den, ψ.num⟩ : G.QFunction 0).logAbs u = - ψ.logAbs u := fun u => by simp only [Desingularization.Patching.UniformizationData.QFunction.logAbs]; ring
  obtain ⟨I, hI⟩ := exists_qIdeal_separating_logAbs_levels (G := G) (⟨ψ.den, ψ.num⟩ : G.QFunction 0) (G.idl s) (show -y2 < -y1 by linarith)
  obtain ⟨t', p1, p2, p3⟩ := hP (Desingularization.Patching.UniformizationData.superlevel K ψ x) ψ 0 1 I t (hK.superlevel ψ x) one_pos (fun u hu => hJF t u (ht' hu))
  have q1 : ∀ u ∈ Desingularization.Patching.UniformizationData.superlevel K ψ x, u ∈ G.See t' (G.mul J (G.mul ψ.num ψ.den)) :=
    fun u hu => G.see_trans t' t _ ⟨p2 hu, ht' hu⟩
  have q2 : ∀ u ∈ Desingularization.Patching.UniformizationData.superlevel K ψ x, ψ.logAbs u ≤ y0 → u ∈ G.See t' (G.idl s) := fun u hu h =>
    (hI t').2 u (hsf t' u (hJF t' u (q1 u hu))) (p1 hu) (by rw [hinv]; linarith)
  obtain ⟨x', y0', r1, a1, a2, a3, r1J, r1s, r1t⟩ := hD (Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel K ψ y0) ψ x) ((hK.sublevel ψ y0).superlevel ψ x) ψ x y0 J s t'
    h0 (fun u hu => hs' ⟨hu.1.1.1, hu.1.1.2.trans (by linarith)⟩)
    (fun u hu => ⟨q1 u ⟨hu.1.1.1, hu.2⟩, q2 u ⟨hu.1.1.1, hu.2⟩ hu.1.1.2⟩)
  obtain ⟨r, g1, g2⟩ := hG 0 (Desingularization.Patching.UniformizationData.superlevel K ψ x) ψ y0' y0 r1 t' (hK.superlevel ψ x).1 a3
    (fun u hu => hJF r1 u (r1J ⟨⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩, hu.1.2⟩))
    (fun u hu => hJF t' u (q1 u hu.1))
    (fun u hu => r1t ⟨⟨⟨hu.1.1.1, hu.1.2⟩, hu.1.1.2⟩, hu.2⟩)
  refine ⟨x', y3, r, a1, by linarith, h4, ?_, ?_, ?_, ?_⟩
  · intro u hu
    change u ∈ Desingularization.Patching.UniformizationData.superlevel K ψ x at hu
    change u ∈ G.See r (G.mul J (G.mul ψ.num ψ.den))
    rcases le_total (ψ.logAbs u) y0 with h' | h'
    · exact Desingularization.Patching.UniformizationData.equivLocus.mem_seenLocus (g1 ⟨hu, h'⟩) (r1J ⟨⟨⟨hu.1, h'⟩, hu.2⟩, hu.2⟩)
    · exact Desingularization.Patching.UniformizationData.equivLocus.mem_seenLocus (g2 ⟨hu, a3.le.trans h'⟩) (q1 u hu)
  · intro u hu
    change u ∈ Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel K ψ x') ψ x at hu
    have hy : ψ.logAbs u ≤ y0 := hu.1.2.trans (by linarith)
    exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans (g1 ⟨⟨hu.1.1, hu.2⟩, hy⟩) (r1s ⟨⟨⟨⟨hu.1.1, hy⟩, hu.2⟩, hu.1.2⟩, hu.2⟩)
  · intro u hu
    change u ∈ Desingularization.Patching.UniformizationData.superlevel K ψ y3 at hu
    have hx : u ∈ Desingularization.Patching.UniformizationData.superlevel K ψ x := ⟨hu.1, by linarith [hu.2]⟩
    have e2 : u ∈ Desingularization.Patching.UniformizationData.equivLocus t' t :=
      ⟨p2 hx, p3 ⟨hx, (hI t).1 u (hsf t u (hJF t u (ht' hx))) (by rw [hinv]; linarith [hu.2])⟩⟩
    exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans (g2 ⟨hx, by linarith [hu.2]⟩) e2
  · intro u hu
    exact (show u ∈ (∅ : Set (G.L 0)) from hu).elim

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
