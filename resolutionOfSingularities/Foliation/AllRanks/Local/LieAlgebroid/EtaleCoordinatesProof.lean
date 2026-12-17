import Foliation.AllRanks.Local.LieAlgebroid.EtaleTranscendenceBasis
import Foliation.AllRanks.Local.LieAlgebroid.TangentModuleOfEtaleCoordinates
import Foliation.AllRanks.Local.Assembly.ChoicesOfFramesExist
import Foliation.AllRanks.Local.Assembly.DenseAmbientChange
import Foliation.AllRanks.Local.TerminalCase.LiftToNormalLinearity

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Statement.RationalCharts Slicing LieAlgebroid Curves.LocalToGlobal

theorem etaleCoordinatesExist : EtaleCoordinatesExist.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D hC e' nl bl hP
  have hV' := Assembly.isValid_restrictToClosure hC
  have hP1 : IsHomogeneousParameterCompletion (Assembly.restrictToClosure D) nl bl := ⟨hP.isHomogeneous, hP.mem_maxIdeal, hP.isRegularSystem⟩
  have hStdK : IsStandardSetup (Assembly.restrictToClosure D).residueField := ⟨inferInstance, inferInstance, hV'.2⟩
  obtain ⟨F, hF⟩ := exists_frame_of_isStandardSetup (Assembly.restrictToClosure D).residueField hStdK
  have hstd : IsStandardFramedSetup (Assembly.restrictToClosure D).residueField F := ⟨hStdK, hF⟩
  have h15 : MaxThickTowerDerivationStructure (Assembly.restrictToClosure D).residueField F := (omegaFacts_of_std _ F hstd).maxThickTower_facts
  obtain ⟨T, hT, hTK⟩ := Curves.Local.BoundedCase.exists_maxThick_tower h15
  obtain ⟨c, hc⟩ := Curves.Local.BoundedCase.maxThickChartExists _ F hstd T hT
  obtain ⟨c2, z, hzK, -, hzi, hzs⟩ := Curves.Local.BoundedCase.integralTranscendenceBasisExists _ F hstd T hT hTK
  have hS : Statement.IsStandardDenseData (⟨0, T, c2, z, c⟩ : DenseBlockData F) := ⟨hstd, hT, hTK, hzK, hzi, hzs, hc⟩
  have hT4 := Foliation.AllRanks.Local.TerminalCase.isMaxThickTowerWithDenseBlock_of_isStandardDenseData hstd _ hS
  obtain ⟨Osh, ev, lx, lt, ly, hG⟩ := exists_localSetting_of_rlData (Assembly.restrictToClosure D) hV' F hstd T c2 z _ hT4 e' nl bl hP1
  set S := TerminalCase.settingOfData (Assembly.restrictToClosure D) F T c2 z (if c2 = 0 then T else T.snoc z) e' nl Osh ev lx lt ly
    with hSdef
  have hSr : S.IsStandardRings := hG.toIsStandardRings
  set eIdx : Fin (Fintype.card S.CoordIndex) ≃ S.CoordIndex := (Fintype.equivFin S.CoordIndex).symm with heIdx
  set cp : Fin (Fintype.card S.CoordIndex) → E := fun p => S.residueCoordLift (eIdx p) with hcp
  let eqv : Fin (Fintype.card S.CoordIndex) ⊕ (Fin D.numBoundary ⊕ Fin e') ≃ Fin (D.numBoundary + e') ⊕ S.CoordIndex :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr finSumFinEquiv eIdx)
  have hSn : ∀ j, S.regularParams j = Fin.append D.n nl j := fun j => rfl
  have htb : coordinateFamily D cp nl = CodimOne.CurvesInputs.paramCoordBasis S ∘ eqv := by
    funext q
    rcases q with p | i | l
    · rfl
    · show D.n i = S.regularParams (finSumFinEquiv (Sum.inl i))
      rw [finSumFinEquiv_apply_left]
      exact (Fin.append_left D.n nl i).symm
    · show nl l = S.regularParams (finSumFinEquiv (Sum.inr l))
      rw [finSumFinEquiv_apply_right]
      exact (Fin.append_right D.n nl l).symm
  refine ⟨Fintype.card S.CoordIndex, cp, fun p => (CodimOne.CurvesInputs.residueCoordLift_mem_O_and_inv_mem_O hSr (eIdx p)).1, ?_, ?_⟩
  · rw [htb]; exact (isTranscendenceBasis_coordinates_and_boundary hSr).comp_equiv eqv
  · intro θ hcθ hnθ hlθ z hz
    have hc' : ∀ q, θ (S.residueCoordLift q) ∈ S.kummerNormalization := fun q => by
      have := hcθ (eIdx.symm q)
      simp only [hcp, Equiv.apply_symm_apply] at this
      exact this
    have hn' : ∀ j, θ (S.regularParams j) ∈ S.kummerNormalization := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j
      · have e1 : S.regularParams (Fin.castAdd e' i) = D.n i := Fin.append_left D.n nl i
        rw [e1]; exact hnθ i
      · have e1 : S.regularParams (Fin.natAdd D.numBoundary l) = nl l := Fin.append_right D.n nl l
        rw [e1]; exact hlθ l
    exact derivation_mapsTo_boundaryNormalization_of_localizedPolynomials hSr θ (derivation_mem_boundaryNormalization_on_localizedPolynomials hSr θ hc' hn') z hz

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid

theorem logDerivations_gradedFree_with_logBasis : TangentModuleGradedFree.{u} := tangentModuleGradedFree_of_etaleCoordinates etaleCoordinatesExist

end Foliation.AllRanks.Local.LieAlgebroid
