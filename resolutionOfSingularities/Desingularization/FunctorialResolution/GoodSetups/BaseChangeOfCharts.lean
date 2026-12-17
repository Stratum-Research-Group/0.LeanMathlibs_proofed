import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.ChartEmbedding
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.DifferentialRank
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.EtaleFrobeniusLift
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange.FittingBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.JetBasisBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeGroupoid
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBound.PieceDimensionBound
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.PieceRelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.UniformDifferentialBounds
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.AwayCharts
import Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.Generators
import Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.IdempotentCharts
import Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.ReesLocalization
import Desingularization.FunctorialResolution.SetupOverBase.StepConditions
namespace Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
open Polynomial

universe u

section
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.piece_charts_smooth_of_relative_dimension : _root_.Desingularization.FunctorialResolution.GoodSetups.PieceChartsSmoothOfRelativeDimension.{u} := by
  intro k _ A K _ _ _ _ Q D e he0 he hQe n n' w₁ w₂ h₁ h₂ hw
  have hR := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.restrictToIdempotent_isRestriction Q e
  have hy₁ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.restrict_mem hR _ _ h₁
  have hy₂ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.restrict_mem hR _ _ h₂
  have hG := (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.relativeDimension_iff k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.restrictToIdempotent Q e) D).1 (hQe _ hR) n n' _ _ hy₁ hy₂
  have hG' := (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.isSmoothOfRelativeDimension_restrict k Q he0 he (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.restrictToIdempotent Q e) hR h₁ h₂ hy₁ hy₂).2 hG
  have hG2 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.IsSmoothOfRelativeDimension D k[X] (Localization.Away (Q.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.polynomialAlgebraOf (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.fieldMapAway k Q h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.coordinateAway Q h₁ h₂)) := by
    haveI i1 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.isLocalization_away_chartDenominator Q (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.chartDenominator_mul_idempotent Q he0 he h₁ h₂ hw] at i1
    haveI i2 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.isLocalization_away_chartDenominator Q h₁ h₂
    have hαβ : (Q.generator (Q.piece_step 0 n' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)) * Q.generator (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0)) * (Q.generator h₁ * Q.generator h₂) =
        (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) * (Q.generator (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) * Q.generator (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)) := by
      apply Subtype.ext
      simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, MulMemClass.coe_mul, AddMonoidAlgebra.single_mul_single]
      congr 1
      ring
    exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.isSmoothOfRelativeDimension_transfer (k := k) (R := Q.bigradedAlgebra) (S := Localization.Away (Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)))
      (S' := Localization.Away (Q.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.chartDenominator Q h₁ h₂) ((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A))
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.fieldMapAway k Q (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.fieldMapAway k Q h₁ h₂)
      (fun c => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.fieldMapAway_apply k Q (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0) c) (fun c => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.fieldMapAway_apply k Q h₁ h₂ c)
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.coordinateAway Q (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.coordinateAway Q h₁ h₂)
      (Q.generator (Q.piece_step 0 n' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)) * Q.generator (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0)) (Q.generator (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) * Q.generator (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0))
      (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) (Q.generator h₁ * Q.generator h₂)
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.coordinateAway_mul Q (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.coordinateAway_mul Q h₁ h₂)
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.isUnit_chartDenominator_away Q (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₁ he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.mul_mem_of_mem_degree_zero Q h₂ he0)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.isUnit_chartDenominator_away Q h₁ h₂) hαβ hG'
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  have key : ∀ p : k[X], algebraMap k[X] (Localization.Away (Q.chartParameter h₁ h₂)) p =
      Polynomial.eval₂ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.fieldMapAway k Q h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.coordinateAway Q h₁ h₂) p := by
    intro p
    show algebraMap (Q.Chart h₁ h₂) _ (Polynomial.eval₂ (algebraMap k (Q.Chart h₁ h₂)) (Q.chartParameter h₁ h₂) p) = _
    exact Polynomial.hom_eval₂ p _ _ _
  exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.isSmoothOfRelativeDimension_of_ringEquiv (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.polynomialAlgebraOf (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.fieldMapAway k Q h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.coordinateAway Q h₁ h₂)) inferInstance (RingEquiv.refl _) (fun p => (key p).symm) hG2
end

section
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ev_algebraMap_eq_zero_of_mem_center {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hQ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts Q) {Λ : Type u} [Field Λ] (P : Q.FibrePoint Λ) (hT : P.HasParameter 0) :
    ∀ x ∈ Q.baseIdeal, P.eval (algebraMap A Q.bigradedAlgebra x) = 0 := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
  have hu' : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)) := by rw [map_mul]; exact hu
  let evC : Q.Chart h₁ h₂ →+* Λ := IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hu'
  have hC : ∀ s, evC (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) = P.eval s := fun s =>
    IsLocalization.Away.lift_eq _ hu' s
  have hT0 : evC (Q.chartParameter h₁ h₂) = 0 := by
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_eq, map_mul, hC, map_mul, hT 0 n' m₂ h₂, zero_mul, zero_mul, zero_mul]
  have hmap := (hQ n n' m₁ m₂ h₁ h₂).2
  intro x hx
  have h1 : algebraMap A (Q.Chart h₁ h₂) x ∈ Ideal.span {Q.chartParameter h₁ h₂} := by
    rw [← hmap]; exact Ideal.mem_map_of_mem _ hx
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
  rw [← hC, ← IsScalarTower.algebraMap_apply, ← hz, map_mul, hT0, mul_zero]

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.isReduced_chart {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsReduced K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : IsReduced (Q.Chart h₁ h₂) := by
  haveI : IsReduced (AddMonoidAlgebra K (Fin 2 →₀ ℕ)) := (inferInstance : IsReduced (MvPolynomial (Fin 2) K))
  haveI : IsReduced (AddMonoidAlgebra K (ℕ × ℕ)) :=
    isReduced_of_injective (AddMonoidAlgebra.mapDomainRingHom K _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.bidegreeEmbedding) (AddMonoidAlgebra.mapDomain_injective _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.bidegreeEmbedding_injective)
  haveI : IsReduced Q.bigradedAlgebra := isReduced_of_injective Q.bigradedAlgebra.val Subtype.val_injective
  exact instIsReducedLocalization _

def _root_.Desingularization.FunctorialResolution.GoodSetups.JetEmbeddingGeneratorsExist : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (A K : Type u) [CommRing A]
    [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced K]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (e m : ℕ) (d : ℕ) (t : Fin d → A),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts Q → Q.baseIdeal.IsPrime → Algebra.Smooth k (A ⧸ Q.baseIdeal) →
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale →
    1 ≤ m → m ≤ p ^ e →
    ∀ (κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e))) (w : Fin J.rank → K)
      (hJ : Q.IsJetBasis (p ^ e) m κ J w), Q.IsPresentedInDegree J.degreeBound →
    ∀ σ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A, (∀ c, Ideal.Quotient.mk _ (σ c) = κ c) →
    ∀ (Dij : Fin J.rank → Fin J.rank → ℕ),
    (∀ (i j : Fin J.rank) (a' b' : ℕ) (hi : J.degree i = (a' + 1, 0)) (hj : J.degree j = (0, b' + 1)),
      let h₁ : w i ∈ Q.piece (a' + 1, 0) := hi ▸ hJ.1 i
      let h₂ : w j ∈ Q.piece (0, b' + 1) := hj ▸ hJ.1 j
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
      (∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = Dij i j) ∧
      Dij i j ≤ J.rank + d) → Q.bigradedAlgebra.FG →
    (∀ (i j : Fin J.rank) (a' b' : ℕ) (hi : J.degree i = (a' + 1, 0)) (hj : J.degree j = (0, b' + 1)),
        let h₁ : w i ∈ Q.piece (a' + 1, 0) := hi ▸ hJ.1 i
        let h₂ : w j ∈ Q.piece (0, b' + 1) := hj ▸ hJ.1 j
        let φ₀ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartPolynomialEval Q σ.toRingHom w J.degree hJ.1 h₁ h₂
        let xf : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank := MvPolynomial.X (some i) * MvPolynomial.X (some j)
        letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
        letI : Algebra k (Localization.Away xf) :=
          ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)).comp
            ((MvPolynomial.C : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank).comp
              (algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e))))).toAlgebra
        ∃ (F : _root_.Desingularization.FunctorialResolution.FormalTubes.GenericallySmoothFamily k (Q.Chart h₁ h₂)) (E : _root_.Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart F (Localization.Away xf)),
          F.parameter = Q.chartParameter h₁ h₂ ∧ F.relativeDimension = Dij i j ∧
          E.parameter = algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf) (MvPolynomial.X none) ∧
          (∀ x : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank, E.restriction (algebraMap _ (Localization.Away xf) x) = φ₀ x) ∧
          ∃ hR : E.numCoords = J.rank + d, ∀ l : Fin (J.rank + d), E.coord (hR ▸ l) =
            algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)
              (Fin.append (fun l' : Fin J.rank => (MvPolynomial.X (some l') : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank))
                (fun i' : Fin d => MvPolynomial.C ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) (t i')⟩) l)) ∧
    (∀ (Λ : Type u) [Field Λ] (P : Q.FibrePoint Λ), P.HasParameter 0 →
      ∃ (i j : Fin J.rank) (a' b' : ℕ) (_ : J.degree i = (a' + 1, 0)) (_ : J.degree j = (0, b' + 1)),
        P.eval (Q.generator (hJ.1 i)) ≠ 0 ∧ P.eval (Q.generator (hJ.1 j)) ≠ 0)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.jet_embedding_generators_exist : _root_.Desingularization.FunctorialResolution.GoodSetups.JetEmbeddingGeneratorsExist.{u} := by
  intro k _ p _ _ _ A K _ _ _ _ _ _ Q e m d t hQ hprime hsmS hEt hm1 hmq κ J w hJ hpres σ hσ
    Dij hchart hFG
  have hm0 : m ≠ 0 := by omega
  refine ⟨fun i j a' b' hi hj => ?_, fun Λ _ P hT => ?_⟩
  · intro h₁ h₂ φ₀ xf
    haveI : Q.baseIdeal.IsPrime := hprime
    letI instC : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI instL : Algebra k (Localization.Away xf) :=
      ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)).comp
        ((MvPolynomial.C : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank).comp
          (algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e))))).toAlgebra
    have hfgC : (letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂); Algebra.FiniteType k[X] (Q.Chart h₁ h₂)) := by
      haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).1 hFG
      haveI : Algebra.FiniteType Q.bigradedAlgebra (Q.Chart h₁ h₂) := instFiniteTypeAway (Q.generator h₁ * Q.generator h₂)
      haveI : Algebra.FiniteType A (Q.Chart h₁ h₂) := Algebra.FiniteType.trans (S := Q.bigradedAlgebra) inferInstance inferInstance
      haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq' rfl
      haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
      letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) :=
        IsScalarTower.of_algebraMap_eq (fun c => by simp [RingHom.algebraMap_toAlgebra])
      exact Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
    obtain ⟨hsm, hrel, hDle⟩ := hchart i j a' b' hi hj
    obtain ⟨hh, hfit⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.pow_mem_fittingIdeal_of_fibres (k := k) (Q.chartParameter h₁ h₂) (Dij i j) hfgC hrel
    have hRT := hQ a' b' (w i) (w j) h₁ h₂
    let F : _root_.Desingularization.FunctorialResolution.FormalTubes.GenericallySmoothFamily k (Q.Chart h₁ h₂) :=
      { parameter := Q.chartParameter h₁ h₂, relativeDimension := Dij i j, fittingExponent := hh, reduced := _root_.Desingularization.FunctorialResolution.GoodSetups.isReduced_chart Q h₁ h₂, parameter_mem_nonZeroDivisors := hRT.1, finiteType := hfgC,
        smooth_away_parameter := hsm, finrank_kaehler_eq := hrel, parameter_pow_mem_fittingIdeal := hfit }
    have hEtL := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.etale_localization_polynomial_chart J.rank d (fun i' => (⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) (t i')⟩ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)))
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.etale_aeval_frobeniusPowerSubalgebra k p A Q.baseIdeal d t e hEt) i j
    obtain ⟨dd, hdd⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.exists_dual_derivations_of_etale _ _ hEtL
    have hIS : ∀ x ∈ Q.baseIdeal ^ m, algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (algebraMap A Q.bigradedAlgebra x) ∈
        Ideal.span {Q.chartParameter h₁ h₂} := fun x hx => by
      rw [← IsScalarTower.algebraMap_apply, ← hRT.2]
      exact Ideal.mem_map_of_mem _ (Ideal.pow_le_self hm0 hx)
    have hkey : ∀ s : Q.bigradedAlgebra, ∃ e', algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s -
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartPolynomialEval Q σ.toRingHom w J.degree hJ.1 h₁ h₂ e' ∈ Ideal.span {Q.chartParameter h₁ h₂} :=
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.exists_polynomial_sub_mem hJ σ.toRingHom (fun c => hσ c) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartPolynomialEval Q σ.toRingHom w J.degree hJ.1 h₁ h₂)
        (fun c => by rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialEval_C, ← IsScalarTower.algebraMap_apply]) (fun l => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialEval_X_some _ _ _ _ _ _ l) _ hIS hpres
    let Eφ : Localization.Away xf →ₐ[k] Q.Chart h₁ h₂ :=
      AlgHom.mk (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialMapAway σ.toRingHom w J.degree hJ.1 h₁ h₂ hi hj) (fun c => by
          show _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialMapAway σ.toRingHom w J.degree hJ.1 h₁ h₂ hi hj (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) _
            (MvPolynomial.C (algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) c))) = algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)
          rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialMapAway_algebraMap, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialEval_C]
          congr 1
          exact σ.commutes c)
    have hT : Eφ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf) (MvPolynomial.X none)) = Q.chartParameter h₁ h₂ := by
      show _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialMapAway σ.toRingHom w J.degree hJ.1 h₁ h₂ hi hj (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf) (MvPolynomial.X none)) = Q.chartParameter h₁ h₂
      rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialMapAway_algebraMap, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialEval_X_none]
    have hon : ∀ b : Q.Chart h₁ h₂, ∃ a : Localization.Away xf, b - Eφ a ∈ Ideal.span {Q.chartParameter h₁ h₂} :=
      fun b => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialMapAway_surjective_mod σ.toRingHom w J.degree hJ.1 h₁ h₂ hi hj (Ideal.span {Q.chartParameter h₁ h₂}) hkey b
    let E : _root_.Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart F (Localization.Away xf) :=
      { parameter := algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf) (MvPolynomial.X none)
        numCoords := J.rank + d
        coord := fun l => algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)
          (Fin.append (fun l' : Fin J.rank => (MvPolynomial.X (some l') : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank))
            (fun i' : Fin d => MvPolynomial.C ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) (t i')⟩) l)
        derivation := fun j' => dd j'.succ
        restriction := Eφ
        etale_coordinates := hEtL
        derivation_parameter := fun j' => by
          have h0 := hdd j'.succ 0
          rw [if_neg (Fin.succ_ne_zero j').symm] at h0
          exact h0
        derivation_coord := fun j' i' => by
          have h0 := hdd j'.succ i'.succ
          simp only [Fin.succ_inj, Fin.cons_succ] at h0
          exact h0
        restriction_parameter := hT
        surjective_mod_parameter := hon
        relativeDimension_le_numCoords := hDle }
    exact ⟨F, E, rfl, rfl, rfl, fun x => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.chartPolynomialMapAway_algebraMap σ.toRingHom w J.degree hJ.1 h₁ h₂ hi hj x, rfl, fun l => rfl⟩
  · have hIS0 := _root_.Desingularization.FunctorialResolution.GoodSetups.ev_algebraMap_eq_zero_of_mem_center Q hQ P hT
    have hlev : ∀ x ∈ Q.baseIdeal ^ m, P.eval (algebraMap A Q.bigradedAlgebra x) = 0 := fun x hx =>
      hIS0 x (Ideal.pow_le_self hm0 hx)
    obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
    have hne1 : P.eval (Q.generator h₁) ≠ 0 := fun h => by rw [h, zero_mul] at hu; exact not_isUnit_zero hu
    have hne2 : P.eval (Q.generator h₂) ≠ 0 := fun h => by rw [h, mul_zero] at hu; exact not_isUnit_zero hu
    obtain ⟨i, ⟨hi2, hi1⟩, hiv⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.exists_jetGenerator_ne_zero hJ hpres P.eval hlev (fun ν => ν.2 = 0 ∧ 1 ≤ ν.1) (by simp)
      (fun x y h => by
        have h1 : x.2 + y.2 = 0 := by simpa using h.1
        have h2 : 1 ≤ x.1 + y.1 := by simpa using h.2
        by_cases hx : 1 ≤ x.1
        · exact Or.inl ⟨by omega, hx⟩
        · exact Or.inr ⟨by omega, by omega⟩) h₁ ⟨rfl, by simp⟩ hne1
    obtain ⟨j, ⟨hj1, hj2⟩, hjv⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.exists_jetGenerator_ne_zero hJ hpres P.eval hlev (fun ν => ν.1 = 0 ∧ 1 ≤ ν.2) (by simp)
      (fun x y h => by
        have h1 : x.1 + y.1 = 0 := by simpa using h.1
        have h2 : 1 ≤ x.2 + y.2 := by simpa using h.2
        by_cases hx : 1 ≤ x.2
        · exact Or.inl ⟨by omega, hx⟩
        · exact Or.inr ⟨by omega, by omega⟩) h₂ ⟨rfl, by simp⟩ hne2
    refine ⟨i, j, (J.degree i).1 - 1, (J.degree j).2 - 1, Prod.ext (by simp; omega) (by simpa using hi2),
      Prod.ext (by simpa using hj1) (by simp; omega), hiv, hjv⟩
end

section
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.chart_constant_bounds_exist_of_generators (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    {ι : Type u} [Fintype ι] (ν : ι → ℕ × ℕ) (x : ι → K) (hx : ∀ i, x i ∈ Q.piece (ν i))
    (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra)
    (hsm : ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂))) :
    ∃ h h₃ : ℕ, ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      (∀ D : ℕ, (letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
          ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
          Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
            P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D) →
        (letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
         Q.chartParameter h₁ h₂ ^ h ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) D)) ∧
      ∀ F : _root_.Desingularization.FunctorialResolution.FormalTubes.GenericallySmoothFamily k (Q.Chart h₁ h₂), F.parameter = Q.chartParameter h₁ h₂ → _root_.Desingularization.FunctorialResolution.FormalTubes.AnnihilatesH1Cotangent F h₃ := by
  classical
  have key : ∀ i j : ι, ∃ hh h3 : ℕ, ∀ (hi : (ν i).2 = 0 ∧ 1 ≤ (ν i).1) (hj : (ν j).1 = 0 ∧ 1 ≤ (ν j).2),
      (letI : Algebra k (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj)) :=
        ((algebraMap A (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj))).comp (algebraMap k A)).toAlgebra
       (∀ D, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.FittingBound k (Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj)) D hh) ∧
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.CotangentKilledByPower k (Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj)) h3) := by
    intro i j
    by_cases hij : ((ν i).2 = 0 ∧ 1 ≤ (ν i).1) ∧ ((ν j).1 = 0 ∧ 1 ≤ (ν j).2)
    · obtain ⟨hi, hj⟩ := hij
      letI : Algebra k (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj)) :=
        ((algebraMap A (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj))).comp (algebraMap k A)).toAlgebra
      haveI : IsReduced (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj)) := _root_.Desingularization.FunctorialResolution.GoodSetups.isReduced_chart Q _ _
      obtain ⟨hh, hH⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.exists_uniform_bounds_on_base (k := k) (Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj))
        (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.chart_finiteType k Q hFG _ _) (hsm _ _ _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj))
      obtain ⟨h3, hH3⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.exists_cotangent_bound (k := k) (Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj))
        (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.chart_finiteType k Q hFG _ _) (hsm _ _ _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj))
      exact ⟨hh, h3, fun _ _ => ⟨hH, hH3⟩⟩
    · exact ⟨0, 0, fun hi hj => absurd ⟨hi, hj⟩ hij⟩
  choose HH H3 hP using key
  refine ⟨Finset.univ.sup (fun p : ι × ι => HH p.1 p.2), Finset.univ.sup (fun p : ι × ι => H3 p.1 p.2),
    fun n n' m₁ m₂ h₁ h₂ => ?_⟩
  have hle1 : ∀ i j, HH i j ≤ Finset.univ.sup (fun p : ι × ι => HH p.1 p.2) := fun i j =>
    Finset.le_sup (f := fun p : ι × ι => HH p.1 p.2) (Finset.mem_univ (i, j))
  have hle3 : ∀ i j, H3 i j ≤ Finset.univ.sup (fun p : ι × ι => H3 p.1 p.2) := fun i j =>
    Finset.le_sup (f := fun p : ι × ι => H3 p.1 p.2) (Finset.mem_univ (i, j))
  have hspan := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.span_chart_generators_eq_top Q ν x hx hgen h₁ h₂
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  refine ⟨fun D hD => ?_, fun F hF => ?_⟩
  · letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hspan _ ?_
    rintro ⟨_, i, j, hi, hj, rfl⟩
    letI : Algebra k (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj)) :=
      ((algebraMap A (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj))).comp (algebraMap k A)).toAlgebra
    obtain ⟨hFi, -⟩ := hP i j hi hj
    obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.fitting_bound_transfer Q h₁ h₂ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj) D _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.chart_finiteType k Q hFG h₁ h₂)
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.chart_finiteType k Q hFG _ _) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.fittingBound_mono (hFi D) (hle1 i j)) hD
    exact ⟨N, by rw [smul_eq_mul]; exact hN⟩
  · apply _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.cotangent_bound_of_data F _ hF
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    intro z
    have hmem : Q.chartParameter h₁ h₂ ^ Finset.univ.sup (fun p : ι × ι => H3 p.1 p.2) • z ∈
        (⊥ : Submodule (Q.Chart h₁ h₂) (Algebra.H1Cotangent k[X] (Q.Chart h₁ h₂))) := by
      refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hspan _ ?_
      rintro ⟨_, i, j, hi, hj, rfl⟩
      letI : Algebra k (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj)) :=
        ((algebraMap A (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj))).comp (algebraMap k A)).toAlgebra
      obtain ⟨-, hH3⟩ := hP i j hi hj
      obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.cotangent_bound_transfer Q h₁ h₂ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_first_axis_piece Q (hx i) hi) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.mem_second_axis_piece Q (hx j) hj) _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.cotangentKilledByPower_mono hH3 (hle3 i j)) z
      exact ⟨N, by rw [hN]; exact Submodule.zero_mem _⟩
    exact (Submodule.mem_bot _).1 hmem

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.chart_constant_bounds_exist : _root_.Desingularization.FunctorialResolution.GoodSetups.ChartConstantBoundsExist.{u} := by
  intro k _ A K _ _ _ _ _ _ Q hFG hsm
  obtain ⟨G, hGm, hgen⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_finite_homogeneous_generators Q hFG
  exact _root_.Desingularization.FunctorialResolution.GoodSetups.chart_constant_bounds_exist_of_generators k A K Q hFG (ι := G) (fun p => p.1.1) (fun p => p.1.2) (fun p => hGm p.1 p.2) hgen hsm

def _root_.Desingularization.FunctorialResolution.GoodSetups.JetEmbeddingGeneratorsExistOfPower : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (A K : Type u) [CommRing A]
    [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced K]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (e m : ℕ) (d : ℕ) (t : Fin d → A) (q : ℕ), q = p ^ e →
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts Q → Q.baseIdeal.IsPrime → Algebra.Smooth k (A ⧸ Q.baseIdeal) →
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale →
    1 ≤ m → m ≤ q →
    ∀ (κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K)
      (hJ : Q.IsJetBasis q m κ J w), Q.IsPresentedInDegree J.degreeBound →
    ∀ σ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →ₐ[k] A, (∀ c, Ideal.Quotient.mk _ (σ c) = κ c) →
    ∀ (Dij : Fin J.rank → Fin J.rank → ℕ),
    (∀ (i j : Fin J.rank) (a' b' : ℕ) (hi : J.degree i = (a' + 1, 0)) (hj : J.degree j = (0, b' + 1)),
      let h₁ : w i ∈ Q.piece (a' + 1, 0) := hi ▸ hJ.1 i
      let h₂ : w j ∈ Q.piece (0, b' + 1) := hj ▸ hJ.1 j
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
      (∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = Dij i j) ∧
      Dij i j ≤ J.rank + d) → Q.bigradedAlgebra.FG →
    (∀ (i j : Fin J.rank) (a' b' : ℕ) (hi : J.degree i = (a' + 1, 0)) (hj : J.degree j = (0, b' + 1)),
        let h₁ : w i ∈ Q.piece (a' + 1, 0) := hi ▸ hJ.1 i
        let h₂ : w j ∈ Q.piece (0, b' + 1) := hj ▸ hJ.1 j
        let φ₀ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartPolynomialEval Q σ.toRingHom w J.degree hJ.1 h₁ h₂
        let xf : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q J.rank := MvPolynomial.X (some i) * MvPolynomial.X (some j)
        letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
        letI : Algebra k (Localization.Away xf) :=
          ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q J.rank) (Localization.Away xf)).comp
            ((MvPolynomial.C : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q J.rank).comp
              (algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)))).toAlgebra
        ∃ (F : _root_.Desingularization.FunctorialResolution.FormalTubes.GenericallySmoothFamily k (Q.Chart h₁ h₂)) (E : _root_.Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart F (Localization.Away xf)),
          F.parameter = Q.chartParameter h₁ h₂ ∧ F.relativeDimension = Dij i j ∧
          E.parameter = algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q J.rank) (Localization.Away xf) (MvPolynomial.X none) ∧
          (∀ x : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q J.rank, E.restriction (algebraMap _ (Localization.Away xf) x) = φ₀ x) ∧
          ∃ hR : E.numCoords = J.rank + d, ∀ l : Fin (J.rank + d), E.coord (hR ▸ l) =
            algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q J.rank) (Localization.Away xf)
              (Fin.append (fun l' : Fin J.rank => (MvPolynomial.X (some l') : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q J.rank))
                (fun i' : Fin d => MvPolynomial.C ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal q (t i')⟩) l)) ∧
    (∀ (Λ : Type u) [Field Λ] (P : Q.FibrePoint Λ), P.HasParameter 0 →
      ∃ (i j : Fin J.rank) (a' b' : ℕ) (_ : J.degree i = (a' + 1, 0)) (_ : J.degree j = (0, b' + 1)),
        P.eval (Q.generator (hJ.1 i)) ≠ 0 ∧ P.eval (Q.generator (hJ.1 j)) ≠ 0)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.jet_embedding_generators_exist_of_power : _root_.Desingularization.FunctorialResolution.GoodSetups.JetEmbeddingGeneratorsExistOfPower.{u} := by
  intro k _ p _ _ _ A K _ _ _ _ _ _ Q e m d t q hq
  subst hq
  exact _root_.Desingularization.FunctorialResolution.GoodSetups.jet_embedding_generators_exist k p A K Q e m d t

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.tube_exists_of_chart_bounds : _root_.Desingularization.FunctorialResolution.GoodSetups.TubeExistsOfChartBounds.{u} := by
  intro k _ A K _ _ _ _ _ Q q m _ S hQ Dij hD0
  have hD := fun i j a' b' (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1)) =>
    hD0 i j a' b' hi hj (hi ▸ S.isJetOf.1 i) (hj ▸ S.isJetOf.1 j)
  haveI := S.perfectField
  haveI := S.p_prime
  haveI := S.charP
  haveI := S.finiteType
  haveI := S.isReduced
  have hm1 : 1 ≤ m := by
    have h1 := S.consts
    have h2 := S.m_eq
    unfold _root_.Desingularization.FunctorialResolution.FormalTubes.AdmissibleExponents at h1
    omega
  obtain ⟨hch, hcov⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.jet_embedding_generators_exist_of_power k S.p A K Q S.e m S.dim S.liftedCoordinates q S.q_eq hQ S.ideal_isPrime
    S.smooth_quotient S.liftedCoordinates_etale hm1 S.m_le_q S.truncatedJetMap S.jetData S.jetElements S.isJetOf S.presented S.jetLift S.jetLift_spec Dij
    (fun i j a' b' hi hj => ⟨(hD i j a' b' hi hj).1.1, (hD i j a' b' hi hj).1.2.1, (hD i j a' b' hi hj).2⟩) S.reesAlgebra_fg
  dsimp only at hch
  choose Fc Ec hFTc hFDc hETc hEφc hRc hEyc using hch
  refine ⟨{ chart := fun i j a' b' hi hj h₁ h₂ => ?_, cover := hcov }⟩
  letI : Algebra k (Q.Chart h₁ h₂) := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra h₁ h₂
  letI : Algebra k (S.TubeRing i j) := S.tubeRingAlgebra i j
  let F := Fc i j a' b' hi hj
  let E := Ec i j a' b' hi hj
  have hFT : F.parameter = Q.chartParameter h₁ h₂ := hFTc i j a' b' hi hj
  have hFD : F.relativeDimension = Dij i j := hFDc i j a' b' hi hj
  have hET := hETc i j a' b' hi hj
  have hEφ := hEφc i j a' b' hi hj
  have hR : E.numCoords = S.jetData.rank + S.dim := hRc i j a' b' hi hj
  have hEy := hEyc i j a' b' hi hj
  have hfit := (hD i j a' b' hi hj).1.2.2.1
  have hH3 := (hD i j a' b' hi hj).1.2.2.2
  let F' : _root_.Desingularization.FunctorialResolution.FormalTubes.GenericallySmoothFamily k (Q.Chart h₁ h₂) :=
    { parameter := F.parameter, relativeDimension := F.relativeDimension, fittingExponent := S.fittingExponent, reduced := F.reduced, parameter_mem_nonZeroDivisors := F.parameter_mem_nonZeroDivisors, finiteType := F.finiteType, smooth_away_parameter := F.smooth_away_parameter,
      finrank_kaehler_eq := F.finrank_kaehler_eq, parameter_pow_mem_fittingIdeal := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.fitting_bound_of_data F _ hFT _ hFD S.fittingExponent hfit }
  let E' : _root_.Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart F' (S.TubeRing i j) :=
    { parameter := E.parameter, numCoords := E.numCoords, coord := E.coord, derivation := E.derivation, restriction := E.restriction, etale_coordinates := E.etale_coordinates, derivation_parameter := E.derivation_parameter, derivation_coord := E.derivation_coord, restriction_parameter := E.restriction_parameter,
      surjective_mod_parameter := E.surjective_mod_parameter, relativeDimension_le_numCoords := E.relativeDimension_le_numCoords }
  refine ⟨F', E', hFT, rfl, hH3 F' hFT, hET, hEφ, hR, fun l => ?_⟩
  rw [hEy l]
  simp only [S.etaleCoordinates_eq]

end

section
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.jet_transition_point_exists : _root_.Desingularization.FunctorialResolution.GoodSetups.JetTransitionPointExists.{u} := by
  intro k _ _ p _ _ e m hm0 hmq A K _ _ _ _ Q κ hκ J w hJ hpres B KB _ _ _ _ a b
    φa φb QB ⟨hφa, hIa, hBa⟩ ⟨hφb, hIb, hBb⟩ l β aT bT can aM bM haM hbM hcA hcB hbijA hbijB
  have hIab : Q.baseIdeal.map a = Q.baseIdeal.map b := hIa.symm.trans hIb
  have sideA : (∀ ν x, x ∈ Q.piece ν → φa x ∈ QB.piece ν) ∧ (∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ J.degreeBound →
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.IsGradedBasis QB (can : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →+* B ⧸ (Q.baseIdeal.map a) ^ m) J.degree (fun l => φa (w l)) ν) := by
    letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (A ⧸ Q.baseIdeal ^ m) := κ.toRingHom.toAlgebra
    letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) :=
      (aT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _).toAlgebra
    letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (B ⧸ (Q.baseIdeal.map a) ^ m) := (aM.toRingHom.comp κ.toRingHom).toAlgebra
    let aMS : A ⧸ Q.baseIdeal ^ m →ₐ[_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m :=
      { aM.toRingHom with commutes' := fun _ => rfl }
    let canS : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →ₐ[_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m :=
      { can.toRingHom with commutes' := fun s => AlgHom.congr_fun hcA s }
    have hbij := hbijA aMS canS (fun _ => rfl) (fun _ => rfl)
    letI : Algebra A B := (a : A →+* B).toAlgebra
    haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
    obtain ⟨Φ, hΦ⟩ := hBa
    refine ⟨fun ν x hx => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx, fun ν hν => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.isGradedBasis_baseChange hJ hν (fun _ => rfl) hbij (fun x => haM x) hΦ hφa
      ?_ _ (fun _ => rfl)⟩
    rw [Ideal.map_pow]
    exact le_rfl
  have sideB : (∀ ν x, x ∈ Q.piece ν → φb x ∈ QB.piece ν) ∧ (∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ J.degreeBound →
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.IsGradedBasis QB (can : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →+* B ⧸ (Q.baseIdeal.map a) ^ m) J.degree (fun l => φb (w l)) ν) := by
    letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (A ⧸ Q.baseIdeal ^ m) := κ.toRingHom.toAlgebra
    letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) :=
      (bT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _).toAlgebra
    letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (B ⧸ (Q.baseIdeal.map a) ^ m) := (bM.toRingHom.comp κ.toRingHom).toAlgebra
    let bMS : A ⧸ Q.baseIdeal ^ m →ₐ[_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m :=
      { bM.toRingHom with commutes' := fun _ => rfl }
    let canS : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →ₐ[_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m :=
      { can.toRingHom with commutes' := fun s => AlgHom.congr_fun hcB s }
    have hbij := hbijB bMS canS (fun _ => rfl) (fun _ => rfl)
    letI : Algebra A B := (b : A →+* B).toAlgebra
    haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x => (b.commutes x).symm
    obtain ⟨Φ, hΦ⟩ := hBb
    refine ⟨fun ν x hx => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx, fun ν hν => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.isGradedBasis_baseChange hJ hν (fun _ => rfl) hbij (fun x => hbM x) hΦ hφb
      ?_ _ (fun _ => rfl)⟩
    rw [Ideal.map_pow]
    show Ideal.map b Q.baseIdeal ^ m ≤ Ideal.map a Q.baseIdeal ^ m
    rw [hIab]
  have hSA : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.IsCompatibleSide κ J w QB (can : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →+* B ⧸ (Q.baseIdeal.map a) ^ m) (a : A →+* B) φa
      (aT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _) := by
    refine ⟨hφa, (Ideal.map_pow (a : A →+* B) Q.baseIdeal m).le, fun c => ?_, sideA.1, sideA.2⟩
    show Ideal.Quotient.mk _ (a (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.jetCoeffLift κ c)) = can (aT c)
    rw [← haM, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotient_mk_jetCoeffLift]
    exact (AlgHom.congr_fun hcA c).symm
  have hSB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.IsCompatibleSide κ J w QB (can : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →+* B ⧸ (Q.baseIdeal.map a) ^ m) (b : A →+* B) φb
      (bT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _) := by
    refine ⟨hφb, ?_, fun c => ?_, sideB.1, sideB.2⟩
    · rw [Ideal.map_pow]
      show Ideal.map b Q.baseIdeal ^ m ≤ Ideal.map a Q.baseIdeal ^ m
      rw [hIab]
    · show Ideal.Quotient.mk _ (b (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.jetCoeffLift κ c)) = can (bT c)
      rw [← hbM, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotient_mk_jetCoeffLift]
      exact (AlgHom.congr_fun hcB c).symm
  obtain ⟨ε, hσ, hσ1, hg⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.exists_groupoidPoint_transitionMatrix hJ hSA hSB
  obtain ⟨xT, hs, ht, hm⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.exists_frameHom_of_isUnit J aT bT ε.matrix ε.matrix_unitCoeff
  refine ⟨xT, (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.points_of_jetBasisChangeIdeal_iff k _ J _ xT).mpr ⟨ε, by rw [hs, hσ], by rw [ht, hσ1], hm.symm⟩, hs, ht, fun i => ?_⟩
  rw [hm, hg]
  exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.jet_sub_sum_transitionMatrix_mem hJ hSA hSB i
end

section
open TensorProduct
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.mem_span_image_of_isBaseChangeData {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] (φK : K →+* KB) (hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a))
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB)
    (hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν) (Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φK x)) {ν : ℕ × ℕ} {z : KB} (hz : z ∈ QB.piece ν) :
    z ∈ Submodule.span B (φK '' (Q.piece ν : Set K)) := by
  have hc : ∀ t : TensorProduct A B Q.bigradedAlgebra, ((Φ t : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)).coeff ν ∈
      Submodule.span B (φK '' (Q.piece ν : Set K)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero]; exact zero_mem _
    | tmul b s =>
      have e1 : b ⊗ₜ[A] s = b • ((1 : B) ⊗ₜ[A] s) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e1, map_smul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.baseChangeEquiv_one_tmul φK hα Q QB hM Φ hΦ s, Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul,
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.coe_mapBigradedAlgebra, Finsupp.smul_apply, AddMonoidAlgebra.coeff_mapRingHom]
      exact Submodule.smul_mem _ b (Submodule.subset_span ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.coeff_mem_reesGradedPiece Q s.2 ν, rfl⟩)
    | add x y hx hy => rw [map_add, AddMemClass.coe_add, AddMonoidAlgebra.coeff_add]; exact add_mem hx hy
  obtain ⟨t, ht⟩ := Φ.surjective (QB.generator hz)
  have := hc t
  rw [ht] at this
  simpa [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial] using this

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.relative_dimension_adds_under_smooth_base_change : _root_.Desingularization.FunctorialResolution.GoodSetups.RelativeDimensionAddsUnderSmoothBaseChange.{u} := by
  intro k _ A K B KB _ _ _ _ _ _ _ _ _ _ _ l hfree hrank φK Q QB hBC0 D e he0 he hyp QBe hRB
  have hφK := hBC0.1
  have hBC := hBC0.2.2
  have hα : ∀ x, φK (algebraMap A K x) = algebraMap B KB (algebraMap A B x) := fun x => RingHom.congr_fun hφK x
  obtain ⟨Φ, hΦ⟩ := hBC
  have hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun ν x hx => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
  have he0' : φK e ∈ QB.piece 0 := hM 0 e he0
  have he' : IsIdempotentElem (φK e) := he.map φK
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.hasRelativeDimension_iff]
  intro n n' y₁ y₂ hy₁ hy₂
  obtain ⟨z₁, hz₁, rfl⟩ : ∃ z₁ ∈ QB.piece (n + 1, 0), algebraMap KB (Localization.Away (φK e)) z₁ = y₁ := by
    have : y₁ ∈ (QBe.piece (n + 1, 0) : Set _) := hy₁
    rw [hRB.2] at this
    exact this
  obtain ⟨z₂, hz₂, rfl⟩ : ∃ z₂ ∈ QB.piece (0, n' + 1), algebraMap KB (Localization.Away (φK e)) z₂ = y₂ := by
    have : y₂ ∈ (QBe.piece (0, n' + 1) : Set _) := hy₂
    rw [hRB.2] at this
    exact this
  refine (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.smoothOfDimension_restriction_iff k QB he0' he' QBe hRB hz₁ hz₂ hy₁ hy₂).mp ?_
  have hs : ∀ (ν : ℕ × ℕ) (z : KB), z ∈ QB.piece ν →
      z * φK e ∈ Submodule.span B ((fun x => φK (x * e)) '' (Q.piece ν : Set K)) := by
    intro ν z hz
    have h1 := _root_.Desingularization.FunctorialResolution.GoodSetups.mem_span_image_of_isBaseChangeData φK hα QB hM Φ hΦ hz
    have h2 : z * φK e ∈ Submodule.map (LinearMap.mulRight B (φK e)) (Submodule.span B (φK '' (Q.piece ν : Set K))) :=
      Submodule.mem_map_of_mem h1
    rw [← Submodule.span_image, Set.image_image] at h2
    have h3 : (fun x => (LinearMap.mulRight B (φK e)) (φK x)) = (fun x => φK (x * e)) := by
      funext x; rw [LinearMap.mulRight_apply, map_mul]
    rwa [h3] at h2
  have hG₁ : (fun x => φK (x * e)) '' (Q.piece (n + 1, 0) : Set K) ⊆ QB.piece (n + 1, 0) := by
    rintro _ ⟨x, hx, rfl⟩; exact hM _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0)
  have hG₂ : (fun x => φK (x * e)) '' (Q.piece (0, n' + 1) : Set K) ⊆ QB.piece (0, n' + 1) := by
    rintro _ ⟨x, hx, rfl⟩; exact hM _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0)
  refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.smoothOfDimension_of_span_cover k QB _ _ hG₁ hG₂ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece QB hz₁ he0') (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece QB hz₂ he0') (hs _ z₁ hz₁) (hs _ z₂ hz₂) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  have hR := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.restrictData_isRestriction Q e
  have hyx := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.restriction_maps_piece hR _ _ hx
  have hyx' := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.restriction_maps_piece hR _ _ hx'
  have hA := (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.smoothOfDimension_restriction_iff k Q he0 he (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.restrictData Q e) hR hx hx' hyx hyx').mpr
    ((_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.hasRelativeDimension_iff k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.restrictData Q e) D).mp (hyp _ hR) _ _ _ _ hyx hyx')
  exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.smoothOfDimension_baseChange k hfree hrank φK hα Q QB hM Φ hΦ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0) hA
end

section
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.piece_dimension_le_jet_rank_add : _root_.Desingularization.FunctorialResolution.GoodSetups.PieceDimensionLeJetRankAdd.{u} := by
  intro k _ A K _ _ _ _ _ Q q m d t hne hFG hCD hPC hEt hm1 κ J w hJ hpres ei D he0 hei hwi hQe
  classical
  obtain ⟨i, hi⟩ := hwi
  have hsup := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBound.sup_idempotentKernel_ne_top hJ hne hei i hi
  obtain ⟨c, c', h₁, h₂, hce, hnu⟩ := hPC ei he0 hei (fun a ha h1 => hsup ((Ideal.eq_top_iff_one _).2
    (Submodule.mem_sup.2 ⟨1 - a, h1, a, (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBound.mem_idempotentKernel hei).2 ha, by ring⟩)))
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) :=
    IsScalarTower.of_algebraMap_eq (fun c => by simp [RingHom.algebraMap_toAlgebra])
  haveI : SMulCommClass k[X] A (Q.Chart h₁ h₂) :=
    ⟨fun x y z => by simp only [Algebra.smul_def]; ring⟩
  have hT : algebraMap k[X] (Q.Chart h₁ h₂) X = Q.chartParameter h₁ h₂ := by
    simp [RingHom.algebraMap_toAlgebra]
  have hRT := hCD 0 0 _ _ h₁ h₂
  have hIS : ∀ x ∈ Q.baseIdeal, algebraMap A (Q.Chart h₁ h₂) x ∈ Ideal.span {Q.chartParameter h₁ h₂} := fun x hx => by
    rw [← hRT.2]; exact Ideal.mem_map_of_mem _ hx
  haveI : Algebra.FiniteType k[X] (Q.Chart h₁ h₂) := by
    haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).1 hFG
    haveI : Algebra.FiniteType Q.bigradedAlgebra (Q.Chart h₁ h₂) := instFiniteTypeAway (Q.generator h₁ * Q.generator h₂)
    haveI : Algebra.FiniteType A (Q.Chart h₁ h₂) :=
      Algebra.FiniteType.trans (S := Q.bigradedAlgebra) inferInstance inferInstance
    haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    exact Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
  let gg : Fin J.rank ⊕ Fin d → Q.Chart h₁ h₂ :=
    Sum.elim (fun l => algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (hJ.1 l))) (fun i => algebraMap A _ (t i))
  let N' : Submodule (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄k[X]] :=
    Submodule.span (Q.Chart h₁ h₂) (Set.range fun i => KaehlerDifferential.D k[X] (Q.Chart h₁ h₂) (gg i)) ⊔
      Ideal.span {Q.chartParameter h₁ h₂} • ⊤
  have hN' : Ideal.span {Q.chartParameter h₁ h₂} • (⊤ : Submodule (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄k[X]]) ≤ N' :=
    le_sup_right
  have hgN : ∀ i, KaehlerDifferential.D k[X] (Q.Chart h₁ h₂) (gg i) ∈ N' := fun i =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  have hA := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.kaehlerD_algebraMap_mem (k := k) Q.baseIdeal t hEt hT hIS N' hN' (fun i => hgN (Sum.inr i))
  have hm0 : m ≠ 0 := by omega
  have hall := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.kaehlerD_mem_of_generators Q hJ hpres hm0 (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))
    (fun x => (IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂) x).symm) hT hIS N' hN'
    (fun l => hgN (Sum.inl l)) hA (Q.generator h₁ * Q.generator h₂)
    (IsLocalization.Away.algebraMap_isUnit _)
    (fun z => by
      obtain ⟨⟨s, _, j, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) z
      exact ⟨s, j, by rw [← map_pow]; exact IsLocalization.mk'_spec _ _ _⟩)
  have hgen : (⊤ : Submodule (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄k[X]]) ≤ N' := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨z, rfl⟩; exact hall z
  obtain ⟨P, hP⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.exists_fibre_rank_le hT hRT.1 hnu gg hgen
  have hrel := (_root_.Desingularization.FunctorialResolution.GoodSetups.piece_charts_smooth_of_relative_dimension k A K Q D ei he0 hei hQe h₁ h₂ hce).2 P
  rw [hrel, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hP
  exact hP

end

section
open TensorProduct
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.mem_span_gens_of_isBaseChangeData {A K C KC : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing C] [CommRing KC]
    [Algebra C KC] [Algebra A C] (φ : K →+* KC)
    (hα : ∀ a, φ (algebraMap A K a) = algebraMap C KC (algebraMap A C a))
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} (QC : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData C KC) (hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν)
    (Φ : TensorProduct A C Q.bigradedAlgebra ≃ₐ[C] QC.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : C),
      ((Φ (b ⊗ₜ Q.generator hx) : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap C KC b * φ x))
    (e : K) {ν : ℕ × ℕ} {z : KC} (hz : z ∈ QC.piece ν) (hze : z * φ e = z) : z ∈ Submodule.span C (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.mapGenerators Q φ e ν) := by
  have h1 := _root_.Desingularization.FunctorialResolution.GoodSetups.mem_span_image_of_isBaseChangeData φ hα QC hM Φ hΦ hz
  have h2 : z * φ e ∈ Submodule.map (LinearMap.mulRight C (φ e)) (Submodule.span C (φ '' (Q.piece ν : Set K))) :=
    Submodule.mem_map_of_mem h1
  rw [← Submodule.span_image, Set.image_image] at h2
  have h3 : (fun x => (LinearMap.mulRight C (φ e)) (φ x)) = (fun x => φ (x * e)) := by
    funext x; rw [LinearMap.mulRight_apply, map_mul]
  rw [h3, hze] at h2
  exact h2

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.chart_good_of_piece_relative_dimension (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsReduced K] [Algebra k A] [Algebra.FiniteType k A]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hSS : Algebra.FiniteType A Q.bigradedAlgebra) (h h₃ : ℕ) (hCC : _root_.Desingularization.FunctorialResolution.SetupOverBase.ChartConstantBounds k Q h h₃)
    {e : K} (he0 : e ∈ Q.piece 0) (hei : IsIdempotentElem e) {a : ℕ}
    (hrel : ∀ Qe : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (Localization.Away e), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsRestriction Q e Qe → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Qe a)
    {n n' : ℕ} {x x' : K} (hx : x ∈ Q.piece (n + 1, 0)) (hx' : x' ∈ Q.piece (0, n' + 1)) :
    letI : Algebra k (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)) :=
        ((algebraMap A (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0))).comp (algebraMap k A)).toAlgebra
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0))
    Algebra.FiniteType k[X] (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)) ∧
      (Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0) ^ h ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.fittingIdeal (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0))
        (KaehlerDifferential k[X] (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0))) a) ∧
      (∀ y : Algebra.H1Cotangent k[X] (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)),
        Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0) ^ h₃ • y = 0) := by
  obtain ⟨hsm0, hrk0⟩ := (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.good_away_chart_iff k Q a (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)).mp (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.good_chart_of_idempotent k Q he0 hei hrel hx hx')
  have hfg0 := _root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.finiteType_of_tower_away (k := k) (B := A) inferInstance (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.finiteType_chart Q hSS (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0))
    (Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0))
  have HF0 := (hCC n n' _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)).1 a hrk0
  letI : Algebra k (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)) :=
    ((algebraMap A (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0))).comp (algebraMap k A)).toAlgebra
  let F : _root_.Desingularization.FunctorialResolution.FormalTubes.GenericallySmoothFamily k (Q.Chart (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)) :=
    { parameter := Q.chartParameter (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)
      relativeDimension := a
      fittingExponent := h
      reduced := _root_.Desingularization.FunctorialResolution.GoodSetups.isReduced_chart Q _ _
      parameter_mem_nonZeroDivisors := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_mem_nonZeroDivisors _ _
      finiteType := hfg0
      smooth_away_parameter := hsm0
      finrank_kaehler_eq := hrk0
      parameter_pow_mem_fittingIdeal := HF0 }
  exact ⟨hfg0, HF0, (hCC n n' _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0)).2 F rfl⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.base_change_charts_good : _root_.Desingularization.FunctorialResolution.GoodSetups.BaseChangeChartsGood.{u} := by
  intro k _ A K C KC _ _ _ _ _ _ _ _ _ _ _ _ _ M _ Q hFG h h₃ hCC s e hP φ QC hBC a ha b hb n n' m₁ m₂ h₁ h₂ hm₁ hm₂
  have he := hP.1
  have horth := hP.2.1
  have hrel := hP.2.2.2
  have hφ := hBC.1
  unfold _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodChart
  by_cases hab : a = b
  swap
  · simp only [if_neg hab]
    refine _root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.chartConditions_of_mul_eq_zero k QC h₁ h₂ ?_ h h₃
    rw [← hm₁, ← hm₂]
    calc m₁ * φ (e a) * (m₂ * φ (e b)) = m₁ * m₂ * φ (e a * e b) := by rw [map_mul]; ring
      _ = 0 := by rw [horth a ha b hb hab, map_zero, mul_zero]
  subst hab
  simp only [if_true]
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.FiniteType A C := Algebra.FiniteType.of_restrictScalars_finiteType k A C
  haveI : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.FormallyEtale A C := Algebra.FormallyEtale.of_isLocalization M
  haveI : Algebra.Smooth A C := {}
  have hα : ∀ x, φ (algebraMap A K x) = algebraMap C KC (algebraMap A C x) :=
    fun x => RingHom.congr_fun hφ x
  obtain ⟨Φ, hΦ⟩ := hBC.2.2
  have hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν := fun ν x hx => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
  obtain ⟨he0, hei⟩ := he a ha
  have hrel' := hrel a ha
  have hs₁ := _root_.Desingularization.FunctorialResolution.GoodSetups.mem_span_gens_of_isBaseChangeData φ hα QC hM Φ hΦ (e a) h₁ hm₁
  have hs₂ := _root_.Desingularization.FunctorialResolution.GoodSetups.mem_span_gens_of_isBaseChangeData φ hα QC hM Φ hΦ (e a) h₂ hm₂
  have hgood := _root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.good_chart_of_smooth_localization k φ hα Q QC hM Φ hΦ he0 hei hrel' h₁ h₂ hs₁ hs₂
  obtain ⟨hsm, hrk⟩ := (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.good_away_chart_iff k QC a h₁ h₂).mp hgood
  have hSS : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
  haveI : Algebra.FiniteType A Q.bigradedAlgebra := hSS
  have hSSC : Algebra.FiniteType C QC.bigradedAlgebra :=
    Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType C (TensorProduct A C Q.bigradedAlgebra)) Φ
  have hfgR := _root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.finiteType_of_tower_away (k := k) (B := C) inferInstance (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.finiteType_chart QC hSSC h₁ h₂) (QC.chartParameter h₁ h₂)
  let sP : Set (QC.Chart h₁ h₂) := Set.range fun p : (Q.piece (n + 1, 0)) × (Q.piece (0, n' + 1)) =>
    _root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.chartRatio QC h₁ h₂ (hM _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q p.1.2 he0)) (hM _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q p.2.2 he0))
  have hspan : Ideal.span sP = ⊤ := by
    refine eq_top_iff.2 ((_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.span_chart_generators_eq_top QC _ _ (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.mapGenerators_subset Q QC φ hM he0 _) (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.mapGenerators_subset Q QC φ hM he0 _) h₁ h₂ hs₁ hs₂
      (QC.Chart h₁ h₂) (IsLocalization.Away.algebraMap_isUnit (S := QC.Chart h₁ h₂) (QC.generator h₁ * QC.generator h₂))).ge.trans
      (Ideal.span_mono ?_))
    rintro _ ⟨_, _, ⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨x', hx'⟩), rfl⟩
  letI : Algebra k (QC.Chart h₁ h₂) := ((algebraMap C (QC.Chart h₁ h₂)).comp (algebraMap k C)).toAlgebra
  refine ⟨hsm, hrk, ?_, ?_⟩
  · refine _root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.fittingIdeal_pow_mem_away (k := k) (QC.chartParameter h₁ h₂) a h hfgR sP hspan ?_
    rintro _ ⟨⟨⟨x, hx⟩, ⟨x', hx'⟩⟩, rfl⟩
    have P := _root_.Desingularization.FunctorialResolution.GoodSetups.chart_good_of_piece_relative_dimension k Q hSS h h₃ hCC he0 hei hrel' hx hx'
    exact (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.chartConditions_of_localization M φ hα Q QC hM Φ hΦ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0) h₁ h₂ a h h₃ P.1 P.2.1 P.2.2).1
  · rintro ⟨T, D, hh, r1, r2, r3, r4, r5, r6⟩ hF
    dsimp only at hF
    subst hF
    unfold _root_.Desingularization.FunctorialResolution.FormalTubes.AnnihilatesH1Cotangent
    refine _root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.cotangentTorsionBound_of_span_eq_top (k := k) (QC.chartParameter h₁ h₂) h₃ sP hspan ?_
    rintro _ ⟨⟨⟨x, hx⟩, ⟨x', hx'⟩⟩, rfl⟩
    have P := _root_.Desingularization.FunctorialResolution.GoodSetups.chart_good_of_piece_relative_dimension k Q hSS h h₃ hCC he0 hei hrel' hx hx'
    exact (_root_.Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.chartConditions_of_localization M φ hα Q QC hM Φ hΦ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx he0) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.mul_idempotent_mem_piece Q hx' he0) h₁ h₂ a h h₃ P.1 P.2.1 P.2.2).2

end

section
set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.chart_fitting_ideal_base_change : _root_.Desingularization.FunctorialResolution.GoodSetups.ChartFittingIdealBaseChange.{u} := by
  intro k _ _ A K B KB _ _ _ _ _ _ _ _ _ _ _ _ l hfree hrank φK Q QB hFG hBC0 n n' m₁ m₂
    h₁ h₂ h₁B h₂B ψ hψel hψA D
  have hφK := hBC0.1
  obtain ⟨Φ, hΦ⟩ := hBC0.2.2
  have hM : ∀ {ν : ℕ × ℕ} {x : K}, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun hx => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
  let g : Q.bigradedAlgebra →+* QB.bigradedAlgebra := Φ.toRingHom.comp
    (Algebra.TensorProduct.includeRight : Q.bigradedAlgebra →ₐ[A] TensorProduct A B Q.bigradedAlgebra).toRingHom
  have hg_el : ∀ {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν), g (Q.generator hx) = QB.generator (hM hx) := by
    intro ν x hx
    apply Subtype.ext
    have := hΦ ν x hx 1
    rw [map_one, one_mul] at this
    exact this
  have hgA : ∀ a : A, g (algebraMap A Q.bigradedAlgebra a) = algebraMap B QB.bigradedAlgebra (algebraMap A B a) := by
    intro a
    show Φ (Algebra.TensorProduct.includeRight (algebraMap A Q.bigradedAlgebra a)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B (TensorProduct A B Q.bigradedAlgebra), AlgEquiv.commutes]
  set ChA := Q.Chart h₁ h₂ with hChA
  set ChB := QB.Chart h₁B h₂B with hChB
  have key : ∀ s : Q.bigradedAlgebra, ψ (algebraMap Q.bigradedAlgebra ChA s) = algebraMap QB.bigradedAlgebra ChB (g s) := by
    have H : ∀ (s : AddMonoidAlgebra K (ℕ × ℕ))
        (hs : s ∈ Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x}),
        ψ (algebraMap Q.bigradedAlgebra ChA ⟨s, hs⟩) = algebraMap QB.bigradedAlgebra ChB (g ⟨s, hs⟩) := by
      intro s hs
      induction hs using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨ν, x, hx, rfl⟩ := hy
        have e1 : (⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x, Algebra.subset_adjoin ⟨ν, x, hx, rfl⟩⟩ : Q.bigradedAlgebra) = Q.generator hx := rfl
        rw [e1, hψel ν x hx (hM hx), hg_el]
      | algebraMap a =>
        have e1 : (⟨algebraMap A _ a, Subalgebra.algebraMap_mem _ a⟩ : Q.bigradedAlgebra) = algebraMap A Q.bigradedAlgebra a := rfl
        rw [e1, hgA, ← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra ChA, hψA,
          ← IsScalarTower.algebraMap_apply B QB.bigradedAlgebra ChB]
      | add x y hx hy ihx ihy =>
        have e1 : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [e1, RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        have e1 : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [e1, map_mul, map_mul, map_mul, map_mul, ihx, ihy]
    rintro ⟨s, hs⟩
    exact H s hs
  have hgf : g (Q.generator h₁ * Q.generator h₂) = QB.generator h₁B * QB.generator h₂B := by
    rw [map_mul, hg_el, hg_el]
  have hψT : ψ (Q.chartParameter h₁ h₂) = QB.chartParameter h₁B h₂B := by
    have hinvA := IsLocalization.Away.mul_invSelf (S := ChA) (Q.generator h₁ * Q.generator h₂)
    have hinvB := IsLocalization.Away.mul_invSelf (S := ChB) (QB.generator h₁B * QB.generator h₂B)
    have hψinv : ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) =
        IsLocalization.Away.invSelf (S := ChB) (QB.generator h₁B * QB.generator h₂B) := by
      have h1 := congrArg ψ hinvA
      rw [map_mul, map_one, key, hgf] at h1
      calc ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))
          = ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) *
              (algebraMap QB.bigradedAlgebra ChB (QB.generator h₁B * QB.generator h₂B) *
                IsLocalization.Away.invSelf (S := ChB) (QB.generator h₁B * QB.generator h₂B)) := by rw [hinvB, mul_one]
        _ = (algebraMap QB.bigradedAlgebra ChB (QB.generator h₁B * QB.generator h₂B) * ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))) *
              IsLocalization.Away.invSelf (S := ChB) (QB.generator h₁B * QB.generator h₂B) := by ring
        _ = _ := by rw [h1, one_mul]
    simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.chartParameter]
    rw [map_mul, hψinv, key, map_mul, hg_el, hg_el]
  letI iSS : Algebra Q.bigradedAlgebra QB.bigradedAlgebra := g.toAlgebra
  letI iASB : Algebra A QB.bigradedAlgebra := ((algebraMap B QB.bigradedAlgebra).comp (algebraMap A B)).toAlgebra
  letI iCh : Algebra ChA ChB := ψ.toAlgebra
  letI sCh : SMul ChA ChB := iCh.toSMul
  haveI t1 : IsScalarTower A B QB.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI t2 : IsScalarTower A Q.bigradedAlgebra QB.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => (hgA a).symm
  have hPB : Algebra.IsPushout A B Q.bigradedAlgebra QB.bigradedAlgebra := by
    rw [Algebra.isPushout_iff]
    exact IsBaseChange.of_equiv Φ.toLinearEquiv (fun x => rfl)
  haveI hPB' : Algebra.IsPushout A Q.bigradedAlgebra B QB.bigradedAlgebra := hPB.symm
  haveI t3 : IsScalarTower Q.bigradedAlgebra ChA ChB := IsScalarTower.of_algebraMap_eq fun s => by
    rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra QB.bigradedAlgebra ChB]
    exact (key s).symm
  haveI t4 : IsScalarTower A B ChB := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A QB.bigradedAlgebra ChB, IsScalarTower.algebraMap_apply B QB.bigradedAlgebra ChB]
    rfl
  haveI t5 : IsScalarTower A ChA ChB := IsScalarTower.of_algebraMap_eq fun a => by
    show _ = ψ _
    rw [hψA, ← IsScalarTower.algebraMap_apply A B ChB]
  have hsub : Algebra.algebraMapSubmonoid QB.bigradedAlgebra (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) =
      Submonoid.powers (QB.generator h₁B * QB.generator h₂B) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact congrArg Submonoid.powers hgf
  haveI hloc : IsLocalization (Algebra.algebraMapSubmonoid QB.bigradedAlgebra (Submonoid.powers (Q.generator h₁ * Q.generator h₂))) ChB := by
    rw [hsub]
    infer_instance
  haveI hPL : Algebra.IsPushout Q.bigradedAlgebra ChA QB.bigradedAlgebra ChB :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) ChA QB.bigradedAlgebra ChB).symm
  haveI hP : Algebra.IsPushout A ChA B ChB :=
    (Algebra.IsPushout.comp_iff A Q.bigradedAlgebra B (S' := QB.bigradedAlgebra) (T := ChA) (T' := ChB)).mpr hPL
  rcases subsingleton_or_nontrivial B with hB | hB
  · haveI : Subsingleton ChB := not_nontrivial_iff_subsingleton.mp fun h =>
      (not_nontrivial_iff_subsingleton.mpr hB) (algebraMap B ChB).domain_nontrivial
    have htop : ∀ I : Ideal ChB, I = ⊤ := fun I =>
      (Ideal.eq_top_iff_one I).2 (by rw [Subsingleton.elim (1 : ChB) 0]; exact I.zero_mem)
    rw [htop (Ideal.map ψ _), htop (_ * _)]
  haveI fs : Algebra.FormallySmooth ChA ChB :=
    Algebra.FormallySmooth.of_equiv (Algebra.IsPushout.equiv A ChA B ChB)
  haveI := hfree
  let bB : Module.Basis (Fin l) B (KaehlerDifferential A B) :=
    Module.finBasisOfFinrankEq B (KaehlerDifferential A B) hrank
  let bCh : Module.Basis (Fin l) ChB (KaehlerDifferential ChA ChB) :=
    (bB.baseChange ChB).map (KaehlerDifferential.tensorKaehlerEquiv A ChA B ChB)
  letI kA : Algebra k ChA := ((algebraMap A ChA).comp (algebraMap k A)).toAlgebra
  letI kB : Algebra k ChB := ((algebraMap B ChB).comp (algebraMap k B)).toAlgebra
  letI XA : Algebra k[X] ChA := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  letI XB : Algebra k[X] ChB := (Polynomial.aeval (QB.chartParameter h₁B h₂B)).toRingHom.toAlgebra
  have hψk : ∀ c : k, ψ (algebraMap k ChA c) = algebraMap k ChB c := fun c => by
    show ψ (algebraMap A ChA (algebraMap k A c)) = algebraMap B ChB (algebraMap k B c)
    rw [hψA, ← IsScalarTower.algebraMap_apply k A B]
  haveI tX : IsScalarTower k[X] ChA ChB := IsScalarTower.of_algebraMap_eq fun p => by
    show Polynomial.aeval (QB.chartParameter h₁B h₂B) p = ψ (Polynomial.aeval (Q.chartParameter h₁ h₂) p)
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hψT]
    congr 1
    exact (RingHom.ext fun c => (hψk c).symm)
  haveI f1 : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
  haveI f2 : Algebra.FiniteType Q.bigradedAlgebra ChA := inferInstance
  haveI f3 : Algebra.FiniteType A ChA := Algebra.FiniteType.trans (S := Q.bigradedAlgebra) f1 f2
  haveI tk : IsScalarTower k A ChA := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI f4 : Algebra.FiniteType k ChA := Algebra.FiniteType.trans (S := A) inferInstance f3
  haveI tkX : IsScalarTower k k[X] ChA := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k ChA c = Polynomial.aeval (Q.chartParameter h₁ h₂) (Polynomial.C c)
    rw [Polynomial.aeval_C]
  haveI f5 : Algebra.FiniteType k[X] ChA := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] ChA
  haveI f6 : Module.Finite ChA (KaehlerDifferential k[X] ChA) := inferInstance
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hψT]
  congr 1
  have hcore := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange.fittingIdeal_kaehlerDifferential_of_formallySmooth_basis (R := k[X]) (S := ChA) (T := ChB) l bCh D
  exact hcore.symm
end

end Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
