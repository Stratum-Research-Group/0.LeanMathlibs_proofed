import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TeichmullerCharNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.GradedTwist
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

namespace HomogeneousIdealNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_twisted_tiltPoint_seminorm_eq (Vp : PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {n : ℕ} (Gb : TorusGrading kb Kb n)
    (D : DoubleChart p Λ K kb Kb) (𝒢 : ChartDistance.GradedChart (p := p) D.C n)
    (hGb2 : ∀ g (x : D.Rb), (x : Kb) ∈ Gb.pc g → ∃ s ∈ 𝒢.𝒜 g, Ideal.Quotient.mk _ s = D.ιb x)
    (gg : Fin n → Oˣ) {τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb} {j jc : D.S →+* WittVector p O} {τ : D.S →+* O}
    (hτ : D.IsChartForm Vp τP τ) (hcorr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j τ)
    (hjc : ∀ u s, s ∈ 𝒢.𝒜 u →
      jc s = ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (gg k)) ^ u k :
        (WittVector p O)ˣ) : WittVector p O) * j s) :
    ∃ (τc : D.S →+* O) (τP'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb), D.IsChartForm Vp τP'' τc ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C jc τc ∧
      ∀ u (x : D.Rb), (x : Kb) ∈ Gb.pc u → τP''.seminorm x = τP.seminorm x := by
  obtain ⟨τc, hτc⟩ := GradedTwistRingHom.exists_twist_of_isTiltPoint 𝒢 Vp hcorr.1 gg
  have hcorr' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C jc τc := GradedTwistRingHom.corresponds_twist 𝒢 Vp gg j jc τ τc hjc hτc hcorr
  obtain ⟨τP'', hτ''⟩ := existsTiltPointOfChartPoint Vp Λ K kb Kb D τc hcorr'.1
  refine ⟨τc, τP'', hτ'', hcorr', fun u x hx => ?_⟩
  obtain ⟨s, hs, he⟩ := hGb2 u x hx
  rw [NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp D τP'' τc hτ'' x s he, NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp D τP τ hτ x s he, hτc u s hs, map_mul,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TeichmullerTorusLift.v_units_eq_one, one_mul]

theorem le_one_on_tiltAffineRing_of_liesOver (Vp : PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {D : DoubleChart p Λ K kb Kb}
    {τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb} {τ : D.S →+* O} (hτ : D.IsChartForm Vp τP τ) {wb : LocalSeminorm kb Kb} (hw : τP.LiesOver wb) :
    ∀ a ∈ D.Rb, a ∈ wb.R ∧ wb.v a ≤ 1 := by
  intro a ha
  refine ⟨hw.1 ▸ hτ.1 ⟨a, ha⟩, ?_⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨a, ha⟩)
  rw [hw.2]
  exact (NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp D τP τ hτ ⟨a, ha⟩ s hs).le.trans (by exact_mod_cast Vp.le_one _)

theorem idealNorm_eq_of_seminorm_eq_on_homogeneous {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hPt : ValuativePointProperties k) {n : ℕ}
    (F : EquivariantBoundaryVariety k K n) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAi : F.G.IsHomogeneous A) (hAX : spec A ⊆ F.X)
    {I : IdealSheaf k K} (hI : F.G.IsHomogeneousIdeal F.X I) {w w' : LocalSeminorm k K} (h1 : ∀ a ∈ A, a ∈ w.R ∧ w.v a ≤ 1)
    (h1' : ∀ a ∈ A, a ∈ w'.R ∧ w'.v a ≤ 1) (hhom : ∀ u, ∀ a ∈ A, a ∈ F.G.pc u → w'.v a = w.v a) :
    idealNorm F.X I w' = idealNorm F.X I w := by
  obtain ⟨S, hSA, hSh, hIS⟩ := hI A hA hAi hAX
  rw [idealNorm_eq_sSup_image_of_le_one hPt F.var hAX hSA hIS w' h1', idealNorm_eq_sSup_image_of_le_one hPt F.var hAX hSA hIS w h1]
  congr 2
  refine Set.image_congr fun s hs => ?_
  obtain ⟨l, hl⟩ := hSh s hs
  exact hhom l s (hSA hs) hl

end HomogeneousIdealNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
