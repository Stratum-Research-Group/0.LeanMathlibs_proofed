import Desingularization.LogResolution.OrthonormalFrames.ResidueFieldFiniteOverGauss
import Desingularization.LogResolution.OrthonormalFrames.ReductionRelationDependence
import Desingularization.LogResolution.OrthonormalFrames.OrthogonalFamilySpan
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalBasisTransport
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ReductionRelations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}

theorem exists_finite_span_reductionSubalgebra [Fact p.Prime] [CharP P p] (hIF : ReductionFiniteOverPolynomial.{u} p) (hR : RestrictTaylorProperties T) (hFlagBasis : IsOrthonormalFlagBasis T.toUltrametricSetting h A)
    (hReductionFinite : T.ReductionFinite h A)
    (hD : ∀ wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P),
      (∀ i, wb i ∈ Algebra.adjoin (residueSubfield T.K') (Set.range (frameVectorReduction hR hFlagBasis))) → AlgebraicIndependent (residueSubfield T.K') wb →
      ∃ D : ℕ, ∀ f : Fin (D + 1) → reductionSubalgebra hR,
        ¬ LinearIndependent (Algebra.adjoin (residueSubfield T.K') (Set.range wb)) fun i => (f i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
    (h5 : ∀ w' : Fin (m + 1) → reductionSubalgebra hR, ¬ AlgebraicIndependent (residueSubfield T.K') w') :
    ∃ (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (s : ℕ) (bb : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)),
      (∀ i, wb i ∈ Algebra.adjoin (residueSubfield T.K') (Set.range (frameVectorReduction hR hFlagBasis))) ∧
      AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField P) wb ∧
      Module.Finite (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb)) (MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) ∧
      (∀ i, bb i ∈ reductionSubalgebra hR) ∧
      ∀ f ∈ reductionSubalgebra hR, f ∈ Submodule.span (Algebra.adjoin (residueSubfield T.K') (Set.range wb)) (Set.range bb) := by
  haveI : CharP (Desingularization.NilpotentDerivations.Reduction.residueField P) p := charP_residueField (P := P)
  haveI : CharP (residueSubfield T.K') p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2
    (Subtype.ext (by push_cast; exact CharP.cast_eq_zero (Desingularization.NilpotentDerivations.Reduction.residueField P) p))
  haveI : IsAlgClosed P := T.big.ac
  haveI : IsAlgClosed (Desingularization.NilpotentDerivations.Reduction.residueField P) := Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.isAlgClosed_normResidueField (F := P)
  exact hIF (residueSubfield T.K') (Desingularization.NilpotentDerivations.Reduction.residueField P) m M (reductionSubalgebra hR) (frameVectorReduction hR hFlagBasis) isFFinite_residueSubfield (frameVectorReduction_mem_reductionSubalgebra hR hFlagBasis)
    (finite_adjoin_frameVectorReduction hR hFlagBasis hReductionFinite) hD h5

end

theorem subfield_closure_generatedSubring {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} (T : UltrametricSetting p η n n' j) :
    Subfield.closure ((generatedSubring T : Subring P) : Set P) = Subfield.closure ((T.K' : Set P) ∪ Set.range η) := by
  refine le_antisymm (Subfield.closure_le.2 fun x hx => ?_) (Subfield.closure_mono fun x hx => ?_)
  · have hle : generatedSubring T ≤ (Subfield.closure ((T.K' : Set P) ∪ Set.range η)).toSubring :=
      Subring.closure_le.2 Subfield.subset_closure
    exact hle hx
  · exact Subring.subset_closure hx

end Desingularization.LogResolution.DeckTransformations.ReductionRelations

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure Desingularization.LogResolution.DeckTransformations.ReductionRelations

set_option maxHeartbeats 1600000 in
theorem tateSpanOfFlagBasis_of_existsOrthonormalBasisOverAdjoin {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsReductionRelation : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsReductionRelation.{u} p) (hRFp : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidueFieldFiniteOverGauss.{u} p) (hSW : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsOrthonormalBasisOverAdjoin.{u} p)
    (hIF : ReductionFiniteOverPolynomial.{u} p) (hMT : MinpolyCoeffMemTate.{u}) (hMinpolyCoeffMemTateDescent : MinpolyCoeffMemTateDescent.{u} p) : TateSpanOfFlagBasis k p := by
  intro K P _ _ _ _ _ η n n' j m T M h A hFlagBasis hReductionFinite
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hRF0 := Desingularization.LogResolution.DeckTransformations.RestrictTaylor.restrictTaylor_spec Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap T
  have hR : RestrictTaylorProperties T := ⟨hRF0.1, hRF0.2.1, hRF0.2.2.1, hRF0.2.2.2.1, hRF0.2.2.2.2⟩
  haveI : IsAlgClosed P := T.big.ac
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  obtain ⟨wb, s, bb, hwb, hind, hfin, hbbR, hspan⟩ := exists_finite_span_reductionSubalgebra hIF hR hFlagBasis hReductionFinite
    (fun wb hwb hind => exists_not_linearIndependent_of_residueFieldFiniteOverGauss hRFp hR hFlagBasis wb hwb hind) (not_algebraicIndependent_succ_of_existsReductionRelation hExistsReductionRelation hR)
  obtain ⟨W, hW, hWr⟩ := exists_polynomial_lift_of_mem_adjoin_frameVectorReduction hR hFlagBasis wb hwb
  set wK : Fin m → T.KK := fun i => evalAmbient (W i) (fun I => (hW i I).1) (frameVectorAmbient hFlagBasis) with hwK
  set w : Fin m → P := fun i => (wK i : P) with hw
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => norm_evalAmbient_le_one hR hFlagBasis (W i) (hW i)
  have hwS : ∀ i, w i ∈ generatedSubring T.toUltrametricSetting := fun i => evalAmbient_mem_generatedSubring hFlagBasis (W i) _
  have hwA : ∀ i, w i ∈ T.toUltrametricSetting.adjoinRangeClosure := fun i => mem_adjoinRangeClosure_of_mem_generatedSubring (hwS i)
  have hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (wK i)) := fun i => (hWr i).symm
  have hindk0 : AlgebraicIndependent (residueSubfield T.K') wb := hind.restrictScalars Subtype.val_injective
  have hG : IsGaussVariables T.K' w := isGaussVariables_of_algebraicIndependent_reduction hR wK hw1 wb hwr hindk0
  choose yb hybA hyb1 hybr using fun i => hbbR i
  have happ := exists_memTateAlgebra_norm_sub_sum_lt_one hR wb wK hw1 hwA hwr bb yb hybA hyb1 hybr hspan
  set Kc : Subfield P := (adjoinVariables T.K' w).topologicalClosure with hKcdef
  have hKc : (Kc : Set P) = closure (adjoinVariables T.K' w : Set P) := rfl
  have hSubfieldClosure := subfield_closure_generatedSubring T.toUltrametricSetting
  have hwF : ∀ i, (wK i : P) ∈ closure (Subfield.closure ((T.K' : Set P) ∪ Set.range η) : Set P) := fun i =>
    subset_closure (hSubfieldClosure ▸ Subfield.subset_closure (hwS i))
  obtain ⟨d, b, hbF, hborth, hbspan⟩ := exists_orthonormalBasis_of_existsOrthonormalBasisOverAdjoin hSW T wK hwF hw1 hG Kc hKc
  obtain ⟨e, he, horth, hspanE⟩ := exists_orthogonal_family_mem_subring_of_basis T.K' Kc w hKc exists_mem_coeffField_norm_eq (generatedSubring T.toUltrametricSetting)
    (fun c hc => mem_generatedSubring_of_mem_coeffField hc) hwS b (fun i => (hbF i).2) (fun i => hSubfieldClosure ▸ (hbF i).1) hborth
    (fun a ha => hbspan a (hSubfieldClosure ▸ ha))
  set eK : Fin d → T.KK := fun i => ⟨e i, hR.sub _ (mem_adjoinRangeClosure_of_mem_generatedSubring (he i).1)⟩ with heK
  have hspanE' : ∀ z ∈ T.toUltrametricSetting.adjoinRangeClosure, z ∈ Submodule.span Kc (Set.range fun i => (eK i : P)) :=
    fun z hz => hspanE z hz
  have hunit := minpoly_coeff_memTateAlgebra_of_norm_le_one (k := k) (K := K) (P := P) (p := p) hR hMT hMinpolyCoeffMemTateDescent wK hw1 hwA wb hwr hind hfin
    Kc hKc eK hspanE'
  have hKK : T.K' ≤ Kc := fun c hc => Subfield.le_topologicalClosure _ ((le_sup_left : T.K' ≤ adjoinVariables T.K' w) hc)
  have hall := exists_radius_memTateAlgebra_minpoly_coeff T.K' exists_mem_coeffField_norm_eq w Kc hKK (adjoinRangeClosureSubring T.toUltrametricSetting) (fun c hc => mem_adjoinRangeClosure_of_mem_generatedSubring (mem_generatedSubring_of_mem_coeffField hc)) hunit
  have hdec := tateSpanOfFiniteReduction_of_prime P T.K' Kc (adjoinRangeClosureSubring T.toUltrametricSetting) j T.u T.opb m d s w e (fun i => (yb i : P))
    (isClosed_coeffField T.toUltrametricSetting) exists_mem_coeffField_norm_eq hG hKc (isClosed_adjoinRangeClosure T.toUltrametricSetting)
    (fun c hc => mem_adjoinRangeClosure_of_mem_generatedSubring (mem_generatedSubring_of_mem_coeffField hc)) hwA (fun i => ⟨mem_adjoinRangeClosure_of_mem_generatedSubring (he i).1, (he i).2⟩)
    (fun i => ⟨hybA i, hyb1 i⟩) horth hspanE hall happ
  have hWx : (fun l => MvPolynomial.eval (fun a => ∑ l, A a l * η (h l)) (W l)) = w := by
    funext i; exact (coe_evalAmbient (T := T) (W i) (fun I => (hW i I).1) (frameVectorAmbient hFlagBasis)).symm
  refine ⟨W, s, fun i => (yb i : P), hW, ?_, fun i => ⟨hybA i, hyb1 i⟩, ?_⟩
  · rw [hWx]; exact hG
  · rw [hWx]; exact hdec

end Desingularization.LogResolution.DeckTransformations
