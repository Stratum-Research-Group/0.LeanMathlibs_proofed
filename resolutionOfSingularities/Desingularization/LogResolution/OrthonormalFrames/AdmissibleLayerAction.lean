import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.BaseToAllSubstitution
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.OrthonormalFrames.CardLtResidueField
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.PowerDecomposition

lemma PowerDecomposition.map_ringHom_comp {σ : Type} {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (F : MvPowerSeries σ A) : map (g.comp f) F = map g (map f F) := by
  ext I
  simp [coeff_map]

theorem everyAdmissibleLayerActs_of_towerInvariantFactors {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTowerInvFactors : TowerInvariantFactors k p) (hTL : FiberSystems.TowerProperties.{u} p) (hBC : StateBaseChangeExists k p) (hC : StateConjugateTriangular k p)
    (hV : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) : EveryAdmissibleLayerActs k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ _ _ hst E L Y hstY
  refine ⟨fun E' g hg => ?_⟩
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
  haveI : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  set iR : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hiR
  set gR : E'.Q →+* E'.Q := (g : E'.Q →+* E'.Q) with hgR
  have hgη : ∀ h, g (E'.i (L.η h)) = E'.i (L.η h) := fun h => hg.2 _ ⟨h, rfl⟩
  have hgI : FiberSystems.IsIsometric g := hg.1
  obtain ⟨τ', hτ', hτA, hτdet⟩ := exists_coordinateChange_of_isVirtualCoordinates hV hFV E.big E'.big t
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) L.η (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L) Y.Φ Y.vc E'.i E'.iso g hgI hgη
  set τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := Sum.elim τ' fun z => z.elim0 with hτdef
  have hτ0 : ∀ x, constantCoeff (τ x) = 0 := by
    intro x
    rcases x with m | z
    · exact (hτ' m).2
    · exact z.elim0
  have hA : ∀ h, subst τ (map (gR.comp iR) (Y.taylor ⟨L.η h, Y.L_le h⟩)) =
      map iR (Y.taylor ⟨L.η h, Y.L_le h⟩) := by
    intro h
    rw [Y.taylor_pointEmbedding h, map_subst_X_inl, map_subst_X_inl, subst_sumElim_subst_X_inl τ' (fun m => (hτ' m).2),
      PowerDecomposition.map_ringHom_comp]
    exact (hτA h).symm
  obtain ⟨S1, hS1, -⟩ := hBC K E.Q v G L.η hF.vff hF.thick (fun h => (Y.iso h).trans (hv h))
    (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L) n t j Y.S E' E.big
  obtain ⟨τ0, σ0, hτ0a, hσ0a, hτσ, hΦc, -, hRel⟩ := hC K E'.Q (E'.i.comp L.η) (E'.i.comp L.η) n t j hj
    S1 S1 g E'.big (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hF) (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) rfl hgI hgη
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry L.η E'.i E'.iso (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L))
  obtain ⟨r, hr⟩ := hstY.tow
  have hMaxE : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hMaxQ : FiberSystems.IsMaximalValuedField E'.Q := ⟨E'.big.ac, E'.big.sph, E'.big.onto⟩
  set W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E'.Q := fun m => map iR (Y.w m) with hWdef
  have hWt : FiberSystems.IsArtinSchreierTower p r W := ((hTL j E.Q hMaxE r Y.w hr).2.2.2 E'.Q iR E'.iso).1
  obtain ⟨hWq, hWiso, -, -⟩ := hTL j E'.Q hMaxQ r W hWt
  obtain ⟨σ, hσaut, hσc, hσeq⟩ := exists_isPolydiscAutomorphism_subst_eq_of_isArtinSchreierTower hTowerInvFactors E'.big W hWt hWq (fun G hG => (hWiso G hG).2) g hgI σ0
    hσ0a (QuotientRel S1 hj κ) (fun a a' ha ha' => hstY.sepE E' S1 hS1 a a' ha ha')
    (fun a a' ha ha' => hRel κ a a' ha ha')
  have hc0 : ∀ m, constantCoeff (Y.c m) = 0 := fun m => (Y.c_int m).2
  set A : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := fun m => subst τ (map (gR.comp iR) (Y.c m)) with hAdef
  set B : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := fun m => subst (fun m' => map iR (Y.c m')) (τ0 m)
    with hBdef
  have hci0 : ∀ m, constantCoeff (map iR (Y.c m)) = 0 := fun m => constantCoeff_map_eq_zero _ (hc0 m)
  have hcg0 : ∀ m, constantCoeff (map (gR.comp iR) (Y.c m)) = 0 := fun m => constantCoeff_map_eq_zero _ (hc0 m)
  have hAB : A = B := by
    refine eq_of_subst_eq_of_generates (p := p) (fun h : S1.M => map gR (S1.Φ h)) ?_ (fun m => Desingularization.LogResolution.DeckTransformations.PowerDecomposition.constantCoeff_subst_eq_zero hτ0 (hcg0 m))
      (fun m => Desingularization.LogResolution.DeckTransformations.PowerDecomposition.constantCoeff_subst_eq_zero hci0 (hτ0a.2 m)) ?_
    · intro N m
      obtain ⟨r', h', a', -, ha'⟩ := S1.vc.gen N m 2 one_lt_two
      refine ⟨r', h', fun s => g (a' s), fun I hI => ?_⟩
      have e1 : coeff I (∑ s, g (a' s) • map gR (S1.Φ (h' s))) = g (coeff I (∑ s, a' s • S1.Φ (h' s))) := by
        simp [map_sum, coeff_map, smul_eq_mul, map_mul, hgR]
      rw [e1, ha' I hI, coeff_X]
      split_ifs <;> simp
    · intro h
      have hh0 : (h : K) ∈ Y.S.M := hS1.1 ▸ h.2
      let h0 : Y.S.M := ⟨h, hh0⟩
      have hS1h : S1.Φ h = map iR (Y.S.Φ h0) := hS1.2 h0 h rfl
      have hmS : (h : K) ∈ S.M := Y.M_eq ▸ hh0
      let h00 : S.M := ⟨h, hmS⟩
      have hT : Y.taylor ⟨L.η h, Y.L_le h⟩ = subst Y.c (Y.S.Φ h0) := by
        have := Y.taylor_eq_subst_coordChange ⟨L.η h00, pointEmbedding_mem_completedFirstVarsField h00⟩ (Y.L_le h)
        rw [flagTaylor_pointEmbedding_eq_seriesMap hP.ac Y h00 h0 rfl] at this
        exact this
      have hB : subst B (map gR (S1.Φ h)) = map iR (Y.taylor ⟨L.η h, Y.L_le h⟩) := by
        rw [hBdef, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hτ0a.2) (hasSubst_of_constantCoeff_eq_zero hci0), ← hΦc h h rfl, hS1h,
          ← map_subst_of_constantCoeff_eq_zero iR hc0, hT]
      have hA' : subst A (map gR (S1.Φ h)) = map iR (Y.taylor ⟨L.η h, Y.L_le h⟩) := by
        rw [hAdef, hS1h, ← PowerDecomposition.map_ringHom_comp, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hcg0) (hasSubst_of_constantCoeff_eq_zero hτ0),
          ← map_subst_of_constantCoeff_eq_zero _ hc0, ← hT]
        exact hA h
      rw [hA', hB]
  have hst' : ∀ i', Y.st' i' = subst Y.c (baseToAll hj (Y.w i')) := Y.w_eq
  refine ⟨τ, σ, fun m => ?_, ?_, hσaut, hσc, hA, fun i => ?_⟩
  · rcases m with m | z
    · exact hτ' m
    · exact z.elim0
  · have := det_sum_fin_zero_eq τ (fun x => x)
    simp only [hτdef, Sum.elim_inl] at this
    rw [this]
    exact hτdet
  · have hW0 : ∀ m, constantCoeff (W m) = 0 := fun m => (hWq.1 m).2
    simp only [hst']
    rw [map_subst_of_constantCoeff_eq_zero _ hc0, map_baseToAll]
    have hR : (fun i' => map iR (subst Y.c (baseToAll hj (Y.w i')))) =
        fun i' => subst (fun m => map iR (Y.c m)) (baseToAll hj (W i')) := by
      funext i'
      rw [map_subst_of_constantCoeff_eq_zero _ hc0, map_baseToAll]
    rw [hR, PowerDecomposition.map_ringHom_comp]
    exact subst_subst_baseToAll_eq_subst hj τ hτ0 _ _ hcg0 hci0 (fun m => map gR (W m)) W σ σ0 hW0 hσ0a.2 τ0 hτσ
      (fun m => congrFun hAB m) hσeq i

end Desingularization.LogResolution.DeckTransformations
