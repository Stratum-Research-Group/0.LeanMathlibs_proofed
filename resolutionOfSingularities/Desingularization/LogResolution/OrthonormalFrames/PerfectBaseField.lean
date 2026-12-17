import Desingularization.LogResolution.OrthonormalFrames.RelationCoeffRigidity
import Desingularization.LogResolution.OrthonormalFrames.LargeValuedField
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinatesByKind
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
open Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

theorem sphericallyComplete_top {E : Type u} [NormedField E] (h : Desingularization.AbsorbingWords.SphericallyComplete E) :
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) := by
  intro S hS hP
  obtain ⟨c, hc⟩ := h ((fun a : (⊤ : Subfield E) × ℝ => ((a.1 : E), a.2)) '' S) (hS.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := hP a ha b hb
    exact ⟨(w : E), by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw1,
      by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw2⟩)
  refine ⟨⟨c, Subfield.mem_top c⟩, ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  intro a ha
  have := hc ((a.1 : E), a.2) ⟨a, ha, rfl⟩
  simpa [Metric.mem_closedBall, Subtype.dist_eq] using this

theorem of_perfectBaseField_of_taylorMapsCompatible {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTaylorMapsCompatible : TaylorMapsCompatible k p .inv) (hIsHomogeneousPolydisc : IsHomogeneousPolydisc k p .inv) (hSK : TaylorPointFixingFrameIsOrigin k p) (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p)
    (hLR : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.SeparatedOfSeparatedAtOne k p) (hFH : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IsFiniteFiberOfSeparated k p) (hW : FrameMatrixStableOfWound.{u} p)
    (hON : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.PreservesResidueOrthonormalityIntoComplete.{u} p) (hRC : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusionAtLevelsOfKind p k .inv)
    (hZ : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsSmallFrameCoordsAtLevelsOfKind p k .inv) (hEx : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.AnchorDistLEOfRowIdentity.{u} p)
    (hT : FiberSystems.TowerProperties.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hBE : FiberSystems.ExistsBigIsometricExtension.{u} k) : FinitePairsOfWound k p := by
  intro K P _ _ _ _ _ v G₀ η n t s e' j hj hv hFr hsj Y hs he hk _hD F Δ hΔ
  obtain ⟨-, -, -, h4, h5, h6⟩ := hTaylorMapsCompatible K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk
  obtain ⟨G⟩ := hGaussField j P Y.T.big
  obtain ⟨β, hβ, hHomogeneousPolydisc⟩ := hIsHomogeneousPolydisc K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk G
  have := charP_coeffField (k := k) Y
  have : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  have hON' : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : Y.T.K' →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → Δ.Fr.PreservesResidueOrthonormality T := fun H _ _ _ T hT =>
    hON Y.T.K' Y.T.an.kst Δ.Fr (sphericallyComplete_top Y.T.sph) H T hT
  have hS1 := separatedAt_flagMatrixImage_of_eq_zero Y G hBE hUE h4 h5 h6 β hβ F Δ
    (hSK K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk F Δ)
  have hFm := isFramed_flagMatrixImage Y G h4 F
  have hWin := distBoundImprovesOfLinked_of_imageFlagMatrixStable Y G h6 β hβ F Δ (imageFlagMatrixStable_of_isWound Y G hW h4 β F Δ hΔ hON' (Fin.elim0 : Fin 0 → Y.T.K'))
  have hRel := relationCoeffsRigid_of_relationConclusion Y G h6 β hβ F Δ (hRC K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk F Δ)
  obtain ⟨ze, hze, hrow⟩ := hZ K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk F Δ
  have hExc := movingBasisDisplacementLe_of_rowIdentity Y G h6 β hβ hEx F Δ ze hze hrow
  obtain ⟨c, hc, hSc⟩ := hLR j P G β hHomogeneousPolydisc (anchorAtGenericPoint Y G h6 β hβ) F.M _ (flagMatrixImage Y G F)
    (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) hFm hWin hRel hS1
  have hFib := hFH j P G β hHomogeneousPolydisc (anchorAtGenericPoint Y G h6 β hβ) F.M _ (flagMatrixImage Y G F)
    (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) c hFm hWin hRel hExc hc hSc
  have hβ' : (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Y.β' := funext hβ
  rw [hβ'] at hFib
  exact setOf_sameBetaValues_finite hT Y.T.big Y.S hj Y.st hFib

end Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
