import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.IdealNormLeastUpperBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WittClassAbsoluteValue
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace adjoinCoords toFun_eq_one_of_isUnitIn exists_forall_eval_eq_one_mvPolynomial untiltFieldAbsoluteValue isNonarchimedean_untiltFieldAbsoluteValue infiniteResidueField_untiltFieldAbsoluteValue mvPolynomialEvalCoords)
open Pointwise
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem exists_liftedUntiltPoint_mem_boundaryTube_of_isUnitIn (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) {V : PerfectCompleteValuation p O}
    (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hS : SharpSurjective V) {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj)
    (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (hO'X : O' ⊆ F.X)
    (hπ : ∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R')
    (P' : UntiltPoint V Λ K tt) [IsDomain (UntiltRing V P'.ξ)] (w : LocalSeminorm Λ K) (hPw : P'.LiesOver w) (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O')
    {R : Subalgebra Λ K} (hRc : w.IsCentredAt R) (A : Subalgebra Λ K) (hAX : spec A ⊆ F.X) (hRA : R ∈ spec A)
    {n : ℕ} (z : Fin n → Kh) (hz : AlgebraicIndependent K z) (mD : MvPolynomial (Fin n) A)
    (β : Fin n →₀ ℕ) (hβ : IsUnitIn R ((mD.coeff β : A) : K))
    (hsub1 : spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)) ⊆ preimageSpace Fh.X O') :
    ∃ (hA : A ≤ P'.R) (t : Fin n → UntiltField V P'.ξ), ∀ wh : LocalSeminorm Λ Kh, (liftedUntiltPoint P' A hA z hz t).LiesOver wh →
      wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') ∧ ∃ R3 ∈ spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)), wh.IsCentredAt R3 := by
  have hAR : A ≤ R := ((hB.spec_iff (A := A) (R := R)).mp hRA).2.1
  have hwA : w.R ∈ spec A := hVar.chart_mem F.var hAX hw.1 (hAR.trans hRc.1)
  have hA : A ≤ P'.R := by
    rw [← hPw.1]
    exact hAR.trans hRc.1
  have hloc : ∀ x ∈ P'.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn P'.R b ∧ x = a / b := by
    rw [← hPw.1]
    exact ((hB.spec_iff (A := A) (R := w.R)).mp hwA).2.2
  set vv := untiltFieldAbsoluteValue V hC P'.dist
  have hna := isNonarchimedean_untiltFieldAbsoluteValue V hC P'.dist
  have hvA : ∀ a : A, vv (untiltHomRestrict P' A hA a) = w.v a := by
    intro a
    rw [hPw.2 a]
    unfold UntiltPoint.seminorm
    rw [dif_pos (hA a.2)]
    rfl
  classical
  obtain ⟨t, ht1, htP⟩ := exists_forall_eval_eq_one_mvPolynomial hna (infiniteResidueField_untiltFieldAbsoluteValue V hC P'.dist hN hS) n
    {MvPolynomial.map (untiltHomRestrict P' A hA) mD}
    (by
      intro Q hQ
      rw [Finset.mem_singleton.mp hQ]
      intro γ
      rw [MvPolynomial.coeff_map, hvA]
      exact (hRc.2 _ (hAR (mD.coeff γ).2)).1)
    (by
      intro Q hQ
      rw [Finset.mem_singleton.mp hQ]
      exact ⟨β, by rw [MvPolynomial.coeff_map, hvA]; exact toFun_eq_one_of_isUnitIn hRc hβ⟩)
  refine ⟨hA, t, fun wh hwh => ?_⟩
  exact mem_boundaryTube_of_liesOver_liftedUntiltPoint hB hVar hId hPt hC F Fh O' hO'X hπ P' w hPw hw A hA hloc
    (fun a ha => (hRc.2 a (hAR ha)).1)
    z hz hsub1 t (fun i => (ht1 i).le) mD rfl (htP _ (Finset.mem_singleton_self _)) wh hwh

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
