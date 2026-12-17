import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LiftedPointBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayFiniteGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CenteredCoordsOnAwayIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WittClassAbsoluteValue
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UnitCoefficientOfUnitEval
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace adjoinCoords isUnitIn_of_mem_spec_away isUnitIn_mul isUnitIn_pow toFun_eq_one_of_isUnitIn away_mul inv_self_mem_away le_away spec_away_subset away_eq_self_of_inv_mem CoeffsBounded exists_forall_eval_eq_one_mvPolynomial untiltFieldAbsoluteValue isNonarchimedean_untiltFieldAbsoluteValue infiniteResidueField_untiltFieldAbsoluteValue mvPolynomialEvalCoords mvPolynomialEvalCoords_mem_adjoinCoords exists_mvPolynomialEvalCoords_eq_of_mem exists_isUnitIn_coeff_of_isUnitIn_mvPolynomialEvalCoords)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem exists_liftedUntiltPoint_isCentredAt_mem_spec_inter (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) {V : PerfectCompleteValuation p O}
    (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hS : SharpSurjective V) {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj)
    (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (hO'X : O' ⊆ F.X)
    (hπ : ∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R')
    (P : UntiltPoint V Λ K tt) [IsDomain (UntiltRing V P.ξ)] (w : LocalSeminorm Λ K) (hPw : P.LiesOver w) (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O')
    {R : Subalgebra Λ K} (hRc : w.IsCentredAt R)
    (A : Subalgebra Λ K) (hA : A ≤ P.R) (hloc : ∀ x ∈ P.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn P.R b ∧ x = a / b)
    (hAR : A ≤ R) {n : ℕ} (z : Fin n → Kh) (hz : AlgebraicIndependent K z) (mD : MvPolynomial (Fin n) A)
    (hD0 : mvPolynomialEvalCoords A z mD ≠ 0) (hch1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)))
    (hsub1 : spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)) ⊆ preimageSpace Fh.X O')
    {C2 : Subalgebra Λ Kh} (hch2 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart C2) {η : Subalgebra Λ Kh} (hη1 : η ∈ spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)))
    (hη2 : η ∈ spec C2) (hdη : Dominates (comapBase η) R) :
    ∃ t : Fin n → UntiltField V P.ξ, ∀ wh : LocalSeminorm Λ Kh, (liftedUntiltPoint P A hA z hz t).LiesOver wh →
      wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') ∧ ∃ R3, R3 ∈ spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)) ∧ R3 ∈ spec C2 ∧ wh.IsCentredAt R3 := by
  set D := mvPolynomialEvalCoords A z mD with hDdef
  set B1 := away (adjoinCoords A z) D
  have hDL : D ∈ adjoinCoords A z := mvPolynomialEvalCoords_mem_adjoinCoords A z mD
  obtain ⟨f1, hf1, g2, hg2, hu1, hu2, heq⟩ := hB.refine hch1 hch2 hη1 hη2
  obtain ⟨k1, hk1⟩ := (hB.mem_away (A := adjoinCoords A z) hDL hD0).mp hf1
  obtain ⟨mf, hmf⟩ := exists_mvPolynomialEvalCoords_eq_of_mem A z hk1
  have hlocη := ((hB.spec_iff (A := B1) (R := η)).mp hη1).1
  have hB1η := ((hB.spec_iff (A := B1) (R := η)).mp hη1).2.1
  have hLη : adjoinCoords A z ≤ η := (le_away _ _).trans hB1η
  have hDu : IsUnitIn η D := isUnitIn_of_mem_spec_away hB hDL hD0 hη1
  have hmfu : IsUnitIn η (mvPolynomialEvalCoords A z mf) := by rw [hmf]; exact isUnitIn_mul (isUnitIn_pow hDu k1) hu1
  obtain ⟨β1, hβ1⟩ := exists_isUnitIn_coeff_of_isUnitIn_mvPolynomialEvalCoords hB A z mD hlocη hLη hDu hAR hdη
  obtain ⟨β2, hβ2⟩ := exists_isUnitIn_coeff_of_isUnitIn_mvPolynomialEvalCoords hB A z mf hlocη hLη hmfu hAR hdη
  set vv := untiltFieldAbsoluteValue V hC P.dist
  have hna := isNonarchimedean_untiltFieldAbsoluteValue V hC P.dist
  have hvA : ∀ a : A, vv (untiltHomRestrict P A hA a) = w.v a := by
    intro a; rw [hPw.2 a]; unfold UntiltPoint.seminorm; rw [dif_pos (hA a.2)]; rfl
  have hCB : ∀ m : MvPolynomial (Fin n) A, CoeffsBounded vv 1 (MvPolynomial.map (untiltHomRestrict P A hA) m) := by
    intro m β; rw [MvPolynomial.coeff_map, hvA]; exact (hRc.2 _ (hAR (m.coeff β).2)).1
  have hone : ∀ (m : MvPolynomial (Fin n) A) β, IsUnitIn R ((m.coeff β : A) : K) →
      vv ((MvPolynomial.map (untiltHomRestrict P A hA) m).coeff β) = 1 := by
    intro m β hu; rw [MvPolynomial.coeff_map, hvA]; exact toFun_eq_one_of_isUnitIn hRc hu
  classical
  obtain ⟨t, ht1, htP⟩ := exists_forall_eval_eq_one_mvPolynomial hna (infiniteResidueField_untiltFieldAbsoluteValue V hC P.dist hN hS) n
    {MvPolynomial.map (untiltHomRestrict P A hA) mD, MvPolynomial.map (untiltHomRestrict P A hA) mf}
    (by intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact hCB _
        · rw [Finset.mem_singleton.mp hQ]; exact hCB _)
    (by intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact ⟨β1, hone _ _ hβ1⟩
        · rw [Finset.mem_singleton.mp hQ]; exact ⟨β2, hone _ _ hβ2⟩)
  have h1 := htP _ (Finset.mem_insert_self _ _)
  have h2 := htP _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨t, fun wh hwh => ?_⟩
  have hmf0 : mvPolynomialEvalCoords A z mf ≠ 0 := hmfu.2.1
  have hD'eq : away (adjoinCoords A z) (mvPolynomialEvalCoords A z (mD * mf)) = away B1 (mvPolynomialEvalCoords A z mf) := by
    rw [map_mul]; exact away_mul _ hDL (mvPolynomialEvalCoords_mem_adjoinCoords A z mf) hD0 hmf0
  have hB1eq : away B1 (mvPolynomialEvalCoords A z mf) = away B1 f1 := by
    have hDk : D ^ k1 ∈ B1 := Subalgebra.pow_mem _ (le_away _ _ hDL) _
    have hDki : (D ^ k1)⁻¹ ∈ B1 := by rw [← inv_pow]; exact Subalgebra.pow_mem _ (inv_self_mem_away _ _) _
    rw [hmf, away_mul B1 hDk hf1 (pow_ne_zero _ hD0) hu1.2.1, away_eq_self_of_inv_mem hDki]
  have hsubD' : spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z (mD * mf))) ⊆ spec B1 := by
    rw [hD'eq]; exact spec_away_subset hB (le_away _ _ (mvPolynomialEvalCoords_mem_adjoinCoords A z mf)) hmf0
  have hsub2 : spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z (mD * mf))) ⊆ spec C2 := by
    rw [hD'eq, hB1eq, heq]; exact spec_away_subset hB hg2 hu2.2.1
  have htD : vv (MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) (mD * mf))) = 1 := by
    rw [map_mul, map_mul, map_mul, h1, h2, mul_one]
  obtain ⟨htube, R3, hTubeMem, hc3⟩ := mem_boundaryTube_of_liesOver_liftedUntiltPoint hB hVar hId hPt hC F Fh O' hO'X hπ P w hPw hw A hA hloc
    (fun a ha => (hRc.2 a (hAR ha)).1) z hz (hsubD'.trans hsub1) t (fun i => (ht1 i).le) (mD * mf) rfl htD wh hwh
  exact ⟨htube, R3, hsubD' hTubeMem, hsub2 hTubeMem, hc3⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
