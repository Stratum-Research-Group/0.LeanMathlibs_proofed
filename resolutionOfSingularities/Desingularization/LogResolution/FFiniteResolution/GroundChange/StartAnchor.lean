import Desingularization.LogResolution.ContractionFlows.StartAnchor
import Desingularization.LogResolution.FFiniteResolution.GroundChange.LeafAnchor
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PosCoeffNormBound
import Desingularization.LogResolution.OrthonormalFrames.GroundTaylorHom
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalityOfLinearDisjoint
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointsDetermined
import Desingularization.LogResolution.PurelyInseparableApproximation.LinearDisjointFreeExtension
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ArtinSchreierFlows Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution Desingularization.LogResolution.ArtinSchreierFlows.StartAnchor

theorem evalTsum_mem_of_isClosed {σ : Type} [LinearOrder σ] [Finite σ] {E : Type u} [NormedField E]
    [IsUltrametricDist E] [CompleteSpace E] (S : Subfield E) (hS : IsClosed (S : Set E)) {a : σ → E}
    (ha : ∀ m, ‖a m‖ < 1) (haS : ∀ m, a m ∈ S) {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hfS : ∀ I, coeff I f ∈ S) : Desingularization.NonarchimedeanAnalysis.evalTsum a f ∈ S := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine hS.mem_of_tendsto (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hf).hasSum (Filter.Eventually.of_forall fun s => ?_)
  refine S.sum_mem fun I _ => S.mul_mem (hfS I) ?_
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  exact S.prod_mem fun m _ => S.pow_mem (haS m) _

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime]

theorem startAnchorExists_of_forallOrthonormal [CharP k p] (hA : FlowMovesApproxHomBounded k p) (hO : Desingularization.LogResolution.DeckTransformations.ForallOrthonormal k p) : StartAnchorExists k p := by
  classical
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ hW W Z
  obtain ⟨ρ₃, hρ₃, hbd⟩ := hA K P v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ
    (orthonormalFlat_of_orthonormality k p hO K P v G η n t s e' j hj hη hFr hsj Y hs he hkap) hW W
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  haveI : CharP Z.Kb p := Z.Kb.subtype.charP Subtype.val_injective p
  haveI : CharP Y.T.an.kst p := Y.T.an.kst.subtype.charP Subtype.val_injective p
  haveI : CompleteSpace Z.E.Q := Desingularization.LogResolution.FiberSystems.TranslationComposition.completeSpace_of_sphericallyComplete Z.E.big.sph
  haveI : CompleteSpace Z.Kb := Z.Kb_closed.completeSpace_coe
  set ρ' : ℝ := max ρ₃ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ₃ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  let al' : Y.T.an.kst →+* Z.Kb := (kappaHom Z).comp Δ.Fr.al
  have hal'_apply : ∀ c, al' c = kappaHom Z (Δ.Fr.al c) := fun c => rfl
  have hal' : ∀ c, ‖al' c‖ ≤ 1 := fun c => by
    rw [hal'_apply, norm_kappaHom]; exact Δ.Fr.al_le c
  have hal'Kc : ∀ c, al' c ∈ coeffFieldAdjoinClosure Z := fun c => coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _)
  have hclose : ∀ c, ‖al' c - embeddingHom Z (Δ.Fr.al c)‖ ≤ ρ' := fun c => by
    have h := norm_startEmbedding_sub_le p Z (Δ.Fr.al c) hρ'0 fun m hm => by
      rw [Δ.al_eq]; exact (hbd c m hm).trans (le_max_left _ _)
    exact h
  have hs0 : ∀ i : Fin Δ.Fr.e0, Δ.Fr.s0 i = Y.T.an.s0 (Fin.cast Δ.e0_eq i) := fun i => by
    have e := Δ.s0_eq (Fin.cast Δ.e0_eq i)
    rwa [Fin.cast_cast, Fin.cast_eq_self] at e
  have hals0 : ∀ i : Fin Δ.Fr.e0, ((Δ.Fr.al (Δ.Fr.s0 i) : Y.T.K') : P) = η (Δ.Fr.s0 i : K) := fun i => by
    rw [Δ.al_eq, hs0 i]; exact Y.T.an.al_s0 _
  have hclass : ∀ i : Fin Δ.Fr.e0, (Δ.Fr.s0 i : K) = lastCoord t hj ∨
      ∃ m : Fin n, (m : ℕ) < j ∧ (Δ.Fr.s0 i : K) = t m := by
    intro i
    obtain ⟨i', hi'⟩ := Y.T.s0_mem (Fin.cast Δ.e0_eq i)
    rw [Y.tb_eq i'] at hi'
    rw [hs0 i, hi']
    rcases Nat.lt_or_ge ((Fin.cast Y.l_eq i' : Fin (j + 1)) : ℕ) j with h | h
    · right; exact ⟨Fin.castLE hj (Fin.cast Y.l_eq i'), by simpa using h, rfl⟩
    · left
      have hlt' := (Fin.cast Y.l_eq i').isLt
      unfold lastCoord; congr 1; ext; simp only [Fin.val_castLE, Fin.val_last]; omega
  have hfix : ∀ i : Fin Δ.Fr.e0, (∃ m : Fin n, (m : ℕ) < j ∧ (Δ.Fr.s0 i : K) = t m) →
      al' (Δ.Fr.s0 i) = embeddingHom Z (Δ.Fr.al (Δ.Fr.s0 i)) := by
    rintro i ⟨m, hm, hmt⟩
    have hB : (Δ.Fr.s0 i : K) ∈ baseSubfield k t j := by
      rw [hmt]; exact IntermediateField.subset_adjoin k _ ⟨m, hm, rfl⟩
    have hψ := W.apply_eq_C_of_base (Δ.Fr.al (Δ.Fr.s0 i)) _ hB (hals0 i)
    exact Subtype.ext (coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z _ hψ)
  by_cases hB : ∃ i₀ : Fin Δ.Fr.e0, (Δ.Fr.s0 i₀ : K) = lastCoord t hj
  · obtain ⟨i₀, hi₀⟩ := hB
    have hlam : ‖((W.lam : Y.T.K') : P)‖ ≤ ρ₃ := by
      have h1 := hbd (Δ.Fr.s0 i₀) 1 one_pos
      rw [← Δ.al_eq, W.mv _ (by rw [hals0, hi₀])] at h1
      simpa [PowerSeries.coeff_C] using h1
    have hb0 : ‖startCoordinate Z‖ ≤ 1 := by
      have := (Z.opbN.2 (fun _ => 0) (fun _ => 0)).2 (.inr 0)
      rw [Z.ε_eq.2 0] at this
      show ‖((startCoordinate Z : Z.Kb) : Z.E.Q)‖ ≤ 1
      rw [coe_startCoordinate]; exact this
    let w : Fin Δ.Fr.e0 ⊕ Fin Δ.Fr.e'' → Z.Kb := Pi.single (Sum.inl i₀) (kappaHom Z W.lam * startCoordinate Z)
    have hwle : ∀ m, ‖w m‖ ≤ ρ' := by
      intro m
      by_cases hm : m = Sum.inl i₀
      · subst hm
        simp only [w, Pi.single_eq_same, norm_mul, norm_kappaHom]
        calc ‖W.lam‖ * ‖startCoordinate Z‖ ≤ ‖W.lam‖ * 1 := mul_le_mul_of_nonneg_left hb0 (norm_nonneg _)
          _ ≤ ρ' := by rw [mul_one]; exact hlam.trans (le_max_left _ _)
      · simp only [w, Pi.single_eq_of_ne hm, norm_zero]; exact hρ'0
    have hw : ∀ m, ‖w m‖ < 1 := fun m => (hwle m).trans_lt hρ'1
    have hwKc : ∀ m, w m ∈ coeffFieldAdjoinClosure Z := by
      intro m
      by_cases hm : m = Sum.inl i₀
      · subst hm
        simp only [w, Pi.single_eq_same]
        exact (coeffFieldAdjoinClosure Z).mul_mem (coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _)) (startCoordinate_mem_coeffFieldAdjoinClosure Z)
      · simp only [w, Pi.single_eq_of_ne hm]; exact (coeffFieldAdjoinClosure Z).zero_mem
    letI : LinearOrder (Fin Δ.Fr.e0 ⊕ Fin Δ.Fr.e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
    let T : Y.T.an.kst →+* MvPowerSeries (Fin Δ.Fr.e0 ⊕ Fin Δ.Fr.e'') Z.Kb :=
      (MvPowerSeries.map al').comp (Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.taylorMap Δ.Fr.s0 Δ.Fr.ss Δ.Fr.pbst al')
    have hTc : ∀ c, T c = MvPowerSeries.map al' (Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.taylorMap Δ.Fr.s0 Δ.Fr.ss Δ.Fr.pbst al' c) :=
      fun c => rfl
    have hTb : ∀ c, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T c) := Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.hasBoundedCoeffs_map_taylorMap Δ.Fr.s0 Δ.Fr.ss Δ.Fr.pbst al' hal'
    let alc : Y.T.an.kst →+* Z.Kb :=
      (Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.evalRingHomBounded hw).comp (T.codRestrict (Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.boundedSubring _ Z.Kb) hTb)
    have halc : ∀ c, alc c = Desingularization.NonarchimedeanAnalysis.evalTsum w (T c) := fun c => rfl
    have hTt : ∀ i, T (Δ.Fr.s0 i) = C (al' (Δ.Fr.s0 i)) + X (Sum.inl i) := fun i =>
      Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.map_taylorMap_eq_C_add_X Δ.Fr.s0 Δ.Fr.ss Δ.Fr.pbst al' al' (Sum.inl i)
    have halc_s0 : ∀ i, alc (Δ.Fr.s0 i) = al' (Δ.Fr.s0 i) + w (Sum.inl i) := fun i => by
      rw [halc, hTt, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hw (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    refine ⟨alc, fun c => ⟨?_, ?_⟩, fun i => ?_, ρ', hρ'1, fun c => ?_⟩
    · rw [halc]
      refine evalTsum_mem_of_isClosed (coeffFieldAdjoinClosure Z) (Subfield.isClosed_topologicalClosure _) hw hwKc (hTb c) fun I => ?_
      rw [hTc, coeff_map]; exact hal'Kc _
    · rw [halc]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hw m).le) _ (hTb c)).trans ?_
      exact ciSup_le fun I => by rw [hTc, coeff_map]; exact hal' _
    · rw [halc_s0]
      by_cases hi : i = i₀
      · subst hi
        simp only [w, Pi.single_eq_same]
        apply Subtype.ext
        have hx : ((Δ.Fr.al (Δ.Fr.s0 i) : Y.T.K') : P) = η (lastCoord t hj) := by rw [hals0, hi₀]
        simp only [Subfield.coe_add, Subfield.coe_mul, hal'_apply, coe_kappaHom, coe_embeddingHom, coe_startCoordinate,
          coeffFieldEmbedding_lastCoord Z _ hx, coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z _ W.lam_mem.1]
        ring
      · have hne : (Sum.inl i : Fin Δ.Fr.e0 ⊕ Fin Δ.Fr.e'') ≠ Sum.inl i₀ := fun h => hi (Sum.inl_injective h)
        simp only [w, Pi.single_eq_of_ne hne, add_zero]
        rcases hclass i with h | h
        · exfalso; apply hi
          have hinj := PositiveCoeffNormBound.injective_of_isPBasis (p := p) Δ.Fr.pbst
          have : Δ.Fr.s0 i = Δ.Fr.s0 i₀ := Subtype.ext (h.trans hi₀.symm)
          exact Sum.inl_injective (hinj (by simpa using this))
        · exact hfix i h
    · have h1 : ‖alc c - al' c‖ ≤ ρ' := by
        have h := Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.norm_evalTsum_sub_constantCoeff_le hρ'0 hρ'1.le hwle hw (hTb c) zero_le_one
          (fun I _ => by rw [hTc, coeff_map]; exact hal' _)
        rw [hTc, MvPowerSeries.constantCoeff_map, (Desingularization.LogResolution.DeckTransformations.GroundTaylorHom.taylorMap_apply_and_constantCoeff Δ.Fr.s0 Δ.Fr.ss Δ.Fr.pbst al').2,
          one_mul] at h
        rw [halc]; exact h
      have : alc c - embeddingHom Z (Δ.Fr.al c) = (alc c - al' c) + (al' c - embeddingHom Z (Δ.Fr.al c)) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hclose c))
  · refine ⟨al', fun c => ⟨hal'Kc c, hal' c⟩, fun i => ?_, ρ', hρ'1, hclose⟩
    rcases hclass i with h | h
    · exact absurd ⟨i, h⟩ hB
    · exact hfix i h

theorem startAnchorExists_of_flowMovesApproxHomBounded [CharP k p] (hA : FlowMovesApproxHomBounded k p) : StartAnchorExists k p :=
  startAnchorExists_of_forallOrthonormal k p hA (Desingularization.LogResolution.DeckTransformations.forallOrthonormal_of_linearDisjoint Desingularization.LogResolution.DeckTransformations.linearDisjointOfPrimaryOfSeparable (Desingularization.LogResolution.DeckTransformations.taylorFactorsThroughSubst_of_existsUniqueTaylorMap Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap)
    (Desingularization.LogResolution.DeckTransformations.taylorPointsDetermined_of_ringHomUniqueAndDisplaced Desingularization.LogResolution.FiberSystems.ringHomUniqueAndDisplaced) (Desingularization.LogResolution.DeckTransformations.restrictionIsometricRingHom_of_existsUniqueTaylorMap Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
