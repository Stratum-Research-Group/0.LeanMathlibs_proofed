import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.BaseChange
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ReesDegrees
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ShiftedSets
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.JetBasisBaseChange
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedClauseOfPairRings
universe u

section

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.normalizedClause_of_pairRing : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeUnderSmoothPairs.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ _ Q 𝔈 𝔞 IS hR hE hE' C hC hN B KB _ _ _ _ _ _ P 𝔈B hRB y _
  classical
  have hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS := hR.2.2.1
  have hFG : Q.bigradedAlgebra.FG := hR.2.2.2.2.2.2.1
  have hFGB : P.baseData.bigradedAlgebra.FG := hRB.2.2.2.2.2.2.1
  let YX : KB → KB → Set KB := fun b b' => _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet P.baseData b b'
  let NS : KB → KB → Set KB := fun b b' =>
    if h : b ∈ P.baseData.piece (0 + 1, 0) ∧ b' ∈ P.baseData.piece (0, 0 + 1) then _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k P.baseData P.relativeDimension b b' h.1 h.2 else ∅
  have hphi : ∀ (φ : K →+* KB) (a : A →ₐ[k] B), (letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (a : A →+* B); _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q P.baseData) →
      ∀ ν x, x ∈ Q.piece ν → φ x ∈ P.baseData.piece ν := by
    intro φ a hbc ν x hx
    letI : Algebra A B := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (a : A →+* B)
    exact hbc.2.2.elim fun Φ hΦ => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
  have h2 : ∀ (a : A →ₐ[k] B) (φ : K →+* KB), (a : A →+* B).Smooth →
      (letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (a : A →+* B); Module.Free B (KaehlerDifferential A B) ∧
        Module.finrank B (KaehlerDifferential A B) = P.relativeDimension) →
      (letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (a : A →+* B); _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q P.baseData) → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.SecondClauseHypothesis B k 𝔈 IS Q φ YX NS := by
    intro a φ hsm hfr hbc c c' hc hc' _ _ hu
    letI : Algebra A B := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (a : A →+* B)
    haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    haveI : Algebra.Smooth A B := hsm
    have hcB : φ c ∈ P.baseData.piece (0 + 1, 0) := hphi φ a hbc _ _ hc
    have hc'B : φ c' ∈ P.baseData.piece (0, 0 + 1) := hphi φ a hbc _ _ hc'
    refine ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.adjoin_ratioSet_baseChange φ Q P.baseData hbc c c' hu, ?_⟩
    have hNS : NS (φ c) (φ c') = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k P.baseData P.relativeDimension (φ c) (φ c') hcB hc'B := dif_pos ⟨hcB, hc'B⟩
    rw [hNS]
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.span_map_normalizedSet k P.relativeDimension hfr.1 hfr.2 φ Q P.baseData hFG hbc c c' hc hc' hcB hc'B hu
  have h1 : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.FirstClauseHypothesis B 𝔈 IS P.firstFractionMap P.secondFractionMap YX NS := by
    intro c₁ c₁' c₂ c₂' hc₁ hc₁' hu₁ hc₂ hc₂' hu₂
    have hb₁ := hphi P.firstFractionMap P.firstMap P.isBaseChange_first _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_one_zero hQ hc₁)
    have hb₁' := hphi P.firstFractionMap P.firstMap P.isBaseChange_first _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_zero_one hQ hc₁')
    have hb₂ := hphi P.secondFractionMap P.secondMap P.isBaseChange_second _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_one_zero hQ hc₂)
    have hb₂' := hphi P.secondFractionMap P.secondMap P.isBaseChange_second _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_zero_one hQ hc₂')
    have e1 : NS (P.firstFractionMap c₁) (P.firstFractionMap c₁') = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k P.baseData P.relativeDimension (P.firstFractionMap c₁) (P.firstFractionMap c₁') hb₁ hb₁' :=
      dif_pos ⟨hb₁, hb₁'⟩
    have e2 : NS (P.secondFractionMap c₂) (P.secondFractionMap c₂') = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k P.baseData P.relativeDimension (P.secondFractionMap c₂) (P.secondFractionMap c₂') hb₂ hb₂' :=
      dif_pos ⟨hb₂, hb₂'⟩
    have u₁ : IsUnit (P.firstFractionMap c₁ * P.firstFractionMap c₁') := by rw [← map_mul]; exact hu₁.map P.firstFractionMap
    have u₂ : IsUnit (P.secondFractionMap c₂ * P.secondFractionMap c₂') := by rw [← map_mul]; exact hu₂.map P.secondFractionMap
    rw [e1, e2]
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.span_normalizedSetShift_eq_overlap k P.baseData hFGB P.relativeDimension hb₁ hb₁' hb₂ hb₂' u₁ u₂
  exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedClause_of_hypotheses k hQ hE hE' hC hN P.firstFractionMap P.secondFractionMap YX NS (h2 P.firstMap P.firstFractionMap P.smooth_first P.free_kaehler_first P.isBaseChange_first)
    (h2 P.secondMap P.secondFractionMap P.smooth_second P.free_kaehler_second P.isBaseChange_second) h1 y

end

end Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedClauseOfPairRings
