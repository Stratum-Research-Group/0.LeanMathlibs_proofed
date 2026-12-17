import Desingularization.LogResolution.PolydiscSubstitutions.MapAlgHomSpan
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorFlowBounds
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

theorem cardLtResidueField_range_comp_of_isometry {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (η : K →ₐ[k] P) (i : P →ₐ[k] Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (i.comp η)) := by
  have hR : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.mk_normResidueField_le_of_norm_map_eq (i : P →+* Q) hi
  have e1 : Cardinal.mk (Set.range (i.comp η)) = Cardinal.mk (Set.range η) := by
    rw [Cardinal.mk_range_eq (i.comp η : K → Q) (i.comp η).toRingHom.injective,
      Cardinal.mk_range_eq (η : K → P) η.toRingHom.injective]
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact lt_of_lt_of_le h.1 hR
  · exact lt_of_lt_of_le h.2 hR

section
variable {k : Type u} [Field k] {p : ℕ}

theorem existsTangentModelState_of_visible [Fact p.Prime] [CharP k p] (hJD : NormDetectingFibersDescent k p) (hSBC : DeckTransformations.StateBaseChangeExists k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p)
    (hHD : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCloseToConstantOfRelativePBasis k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {v : Valuation K ℝ≥0} {G : GroundField p K v} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {s e' j : ℕ} (hj : j ≤ n)
    (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j) (hη : ∀ g, ‖η g‖ = v g) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p η t j) (E : BigIsometricExtension k P) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hy : IsRelativePBasis (baseSubfield k t j) y) (hF : IsFiberSystem (baseSubfield k t j) y η Ψ)
    (hH3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => E.i (η h)) (fun h => map (E.i : P →+* E.Q) (Ψ h)))
    (F : Subfield E.Q) (z : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q)
    (hz : ∀ l, z l ∈ Submodule.span F (Set.range fun h => map (E.i : P →+* E.Q) (Ψ h)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z l))
    (hind : ∀ (Gp : MvPolynomial (Fin (n - j)) E.Q) I, ∃ I',
      ‖Gp.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z Gp)‖) :
    ExistsTangentModelState k p v t j s e' := by
  obtain ⟨S', -, -⟩ := hSBC K P v G η hfr.vff hfr.thick hη hSm n t j S E hbig
  obtain ⟨Ψ', hΨ', hF'⟩ := (hFV K P (n - j) (baseSubfield k t j) y η Ψ hbig hy hF hSm).1 E.Q E.i E.iso
  have hη' : ∀ g, ‖(E.i.comp η) g‖ = v g := fun g => by simp [E.iso, hη]
  have hSm' : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (E.i.comp η)) := cardLtResidueField_range_comp_of_isometry η E.i E.iso hSm
  have hr : (⇑Ψ') = fun h => map (E.i : P →+* E.Q) (Ψ h) := funext hΨ'
  have hJ := hJD K E.Q v G (E.i.comp η) hfr.vff hfr.thick hη' hSm' n t j hj S' y Ψ' E.big
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) hy hF'
    ⟨z, fun l => ⟨by rw [hr]; exact mem_span_of_mem_span_subfield F _ (hz l).1, (hz l).2⟩, hind⟩
  have hH3' : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (E.i.comp η) Ψ' := by
    rw [hr]; exact hH3
  have hS3 := hHD K E.Q v G (E.i.comp η) hfr.vff hfr.thick hη' hSm' n t s e' j hj S' y Ψ' hfr hsj E.big hy hF'
    hH3'
  exact ⟨E.Q, inferInstance, inferInstance, inferInstance, E.i.comp η, E.big, hη', ⟨hSm'.1, hSm'.2⟩, S', hJ, hS3⟩

end
end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
