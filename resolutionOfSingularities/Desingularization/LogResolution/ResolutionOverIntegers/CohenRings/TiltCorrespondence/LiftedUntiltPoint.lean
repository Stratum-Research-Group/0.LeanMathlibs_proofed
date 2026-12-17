import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfRingHom
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WittClassAbsoluteValue
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (adjoinCoords mvPolynomialEquivAdjoin mvPolynomialEquivAdjoin_apply mvPolynomialEvalCoords mvPolynomialEvalCoords_C_algebraMap mvPolynomialEvalCoords_mem_adjoinCoords)
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] {mm : ℕ} {tt : Fin mm → Λ}
variable {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K tt) (A : Subalgebra Λ K) (hA : A ≤ P.R) {n : ℕ} (z : Fin n → Kh)
  (hz : AlgebraicIndependent K z) [IsDomain (UntiltRing V P.ξ)]

noncomputable def untiltHomRestrict : A →+* UntiltField V P.ξ := P.η.comp (Subalgebra.inclusion hA).toRingHom

theorem untiltHomRestrict_apply (a : A) : untiltHomRestrict P A hA a = P.η ⟨a, hA a.2⟩ := rfl

noncomputable def evalCoordsHom (t : Fin n → UntiltField V P.ξ) : adjoinCoords A z →+* UntiltField V P.ξ :=
  (MvPolynomial.eval₂Hom (untiltHomRestrict P A hA) t).comp (mvPolynomialEquivAdjoin A z hz).symm.toRingHom

theorem evalCoordsHom_algebraMap (t : Fin n → UntiltField V P.ξ) (r : Λ) :
    evalCoordsHom P A hA z hz t (algebraMap Λ (adjoinCoords A z) r) = P.η (algebraMap Λ P.R r) := by
  have e : (mvPolynomialEquivAdjoin A z hz).symm (algebraMap Λ (adjoinCoords A z) r) = MvPolynomial.C (algebraMap Λ A r) := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [mvPolynomialEquivAdjoin_apply, mvPolynomialEvalCoords_C_algebraMap]; rfl
  show MvPolynomial.eval₂Hom (untiltHomRestrict P A hA) t ((mvPolynomialEquivAdjoin A z hz).symm (algebraMap Λ (adjoinCoords A z) r)) = _
  rw [e, MvPolynomial.eval₂Hom_C, untiltHomRestrict_apply]
  rfl

theorem evalCoordsHom_mvPolynomialEvalCoords (t : Fin n → UntiltField V P.ξ) (m : MvPolynomial (Fin n) A) :
    evalCoordsHom P A hA z hz t ⟨mvPolynomialEvalCoords A z m, mvPolynomialEvalCoords_mem_adjoinCoords A z m⟩ = MvPolynomial.eval₂ (untiltHomRestrict P A hA) t m := by
  show MvPolynomial.eval₂Hom (untiltHomRestrict P A hA) t ((mvPolynomialEquivAdjoin A z hz).symm ⟨mvPolynomialEvalCoords A z m, mvPolynomialEvalCoords_mem_adjoinCoords A z m⟩) = _
  have : (⟨mvPolynomialEvalCoords A z m, mvPolynomialEvalCoords_mem_adjoinCoords A z m⟩ : adjoinCoords A z) = mvPolynomialEquivAdjoin A z hz m := rfl
  rw [this, RingEquiv.symm_apply_apply]; rfl

noncomputable def liftedUntiltPoint (t : Fin n → UntiltField V P.ξ) : UntiltPoint V Λ Kh tt :=
  untiltPointOfRingHom V (adjoinCoords A z) P.ξ (evalCoordsHom P A hA z hz t) tt P.dist
    (fun i => by rw [evalCoordsHom_algebraMap]; exact P.adm i) (fun c => by rw [evalCoordsHom_algebraMap]; exact P.bdd c)

theorem liftedUntiltPoint_support (t : Fin n → UntiltField V P.ξ) :
    (liftedUntiltPoint P A hA z hz t).R = localizationAt (adjoinCoords A z) (RingHom.ker (evalCoordsHom P A hA z hz t)) := rfl

theorem adjoinCoords_le_liftedUntiltPoint_support (t : Fin n → UntiltField V P.ξ) : adjoinCoords A z ≤ (liftedUntiltPoint P A hA z hz t).R := le_localizationAt _ _

theorem liftedUntiltPoint_eval (t : Fin n → UntiltField V P.ξ) (m : MvPolynomial (Fin n) A) (h : mvPolynomialEvalCoords A z m ∈ (liftedUntiltPoint P A hA z hz t).R) :
    (liftedUntiltPoint P A hA z hz t).η ⟨mvPolynomialEvalCoords A z m, h⟩ = MvPolynomial.eval₂ (untiltHomRestrict P A hA) t m := by
  rw [← evalCoordsHom_mvPolynomialEvalCoords P A hA z hz t m]
  exact untiltPointOfRingHom_eval V (adjoinCoords A z) P.ξ (evalCoordsHom P A hA z hz t) tt P.dist _ _ ⟨mvPolynomialEvalCoords A z m, mvPolynomialEvalCoords_mem_adjoinCoords A z m⟩ h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
