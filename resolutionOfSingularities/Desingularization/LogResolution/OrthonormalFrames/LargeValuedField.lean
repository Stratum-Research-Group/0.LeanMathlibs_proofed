import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.LogResolution.IsometricExtensions.FreeAutGroupOfFinite
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma charP_of_algebra [CharP k p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap k P).injective p

lemma isMaximalValuedField_of_isLargeValuedField (h : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : IsMaximalValuedField P := ⟨h.ac, h.sph, h.onto⟩

theorem setOf_sameBetaValues_finite [CharP k p] (hT : TowerProperties.{u} p) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p ι t j) (hj : j ≤ n)
    {κ : QuotientKind} {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hst : IsQuotientCoordinates S hj κ w β') (hF : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β').Finite) :
    {a | SameBetaValues S hj 0 a}.Finite := by
  have : CharP P p := charP_of_algebra (k := k)
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hb.sph
  obtain ⟨r, htow⟩ := hst.tow
  have hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0 := hst.quot.1
  have hT' := ((hT j P (isMaximalValuedField_of_isLargeValuedField hb) r w htow).2.2.2 P (RingHom.id P) (fun x => rfl)).2.1
  have hsub : {a | SameBetaValues S hj 0 a} ⊆ ⋃ z ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β',
      {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (RingHom.id P) (w m)) = (z : Fin j → P) m} := by
    intro a ha
    obtain ⟨-, ha1, ha2⟩ := ha
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    refine ⟨mapPoint w a, ⟨inOpenUnitPolydisc_mapPoint (ArtinSchreierTowerFiber.isIntegralConstantCoeffLtOne_of_hasIntegralCoeffs hw) ha1, fun m => ?_⟩, ha1, fun m => by simp [mapPoint]⟩
    have h1 := ha2 m
    rw [(hst.fac m).2, ArtinSchreierTowerFiber.evalTsum_subst hw inOpenUnitPolydisc_zero (hst.fac m).1,
      ArtinSchreierTowerFiber.evalTsum_subst hw ha1 (hst.fac m).1, ArtinSchreierTowerFiber.mapPoint_zero hw, evalTsum_zero] at h1
    exact h1.symm
  refine Set.Finite.subset (Set.Finite.biUnion hF fun z _ => ?_) hsub
  exact Set.finite_of_encard_le_coe (hT' z)

end
end Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix
