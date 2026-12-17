import Desingularization.SemistableReduction.SncBlowups.RefinementOfSmallerCodim
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LogRegularNormalCrossings
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
universe u

namespace NormalCrossingsModels
theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isPrincipalAt_pullback_of_mem_normalizedBlowup_mulIdeal {k : Type u} [Field k] (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {I₂ Ψ : Desingularization.LogRegularModels.IdealSheaf k A.K} (h2 : A.IsStable I₂) (hΨ : A.IsStable Ψ) {R₃ : Subalgebra k A.K}
    (hR₃ : R₃ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal I₂ Ψ)) (hloc : BirationalAlgebra.IsLocalSubalgebra R₃) : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space Ψ) R₃ := by
  have hv2 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup hN A h2
  have hov2 : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) A.space := (hN.var A.F.var h2.1.1).2.1.1
  have hidl : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) (Desingularization.LogRegularModels.pullback A.space Ψ) := (hI.pull_idl A.F.var (isOpenSubspace_self hV hv2) hov2 hΨ.1.1).1
  rw [(hN2.mul A.F.var h2.1.1 hΨ.1.1).1] at hR₃
  have hvar := hN.var hv2 hidl
  obtain ⟨R₂, hR₂, hd⟩ := hvar.2.1.1 R₃ hR₃
  have e := hI.pull_pull (J := Ψ) A.F.var hv2 hov2 hloc ⟨R₂, hR₂, hd⟩
  obtain ⟨g, hg⟩ := hvar.2.2.1 R₃ hR₃
  exact ⟨g, by rw [← e]; exact hg⟩
end NormalCrossingsModels

namespace NormalCrossingsModels
theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.mem_normalizedBlowup_mulIdeal_of_isPrincipalAt {k : Type u} [Field k] (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {I₂ Ψ : Desingularization.LogRegularModels.IdealSheaf k A.K} (h2 : A.IsStable I₂) (hΨ : A.IsStable Ψ) {R : Subalgebra k A.K}
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂) (hpr : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space Ψ) R) : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal I₂ Ψ) := by
  have hv2 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup hN A h2
  have hov2 : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) A.space := (hN.var A.F.var h2.1.1).2.1.1
  have hidl : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) (Desingularization.LogRegularModels.pullback A.space Ψ) := (hI.pull_idl A.F.var (isOpenSubspace_self hV hv2) hov2 hΨ.1.1).1
  rw [(hN2.mul A.F.var h2.1.1 hΨ.1.1).1]
  exact (hN.of_princ hv2 hidl hR).2 hpr
end NormalCrossingsModels

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsRefinementOfSmallerCodim {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
    (hSI : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata k) (hLR : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k) (hLS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupPrincipalizesGoodLocus k) (hPrincipalizationCalculus : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k) (hLI : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals k)
    (hBoundaryStrataProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties k) (hSCut : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumClosureProperties k) (hLK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k) (hModelAsFrame : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k) (hSn : SncLogCoordProperties k)
    (hLE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (hP : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k) (hTubeTopology : TubeTopology k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRefinementOfSmallerCodim k := by
  intro A m s hcod hsm Z Ψ C hZ hΨ hCL hsee hind
  obtain ⟨I₁, h1, _, h1e⟩ := hLS A Z Ψ hZ hΨ
  obtain ⟨I₂, h2, h2o, h2s, _, h2e⟩ := hLR A I₁ h1
  have h3 : A.IsStable (mulIdeal I₂ Ψ) := ((hSO A.K A.j A.F A.c).2 I₂ Ψ h2 hΨ).2.1
  have hv3 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup hN A h3
  obtain ⟨F', c', hX', hloc, pp⟩ := hLE A (mulIdeal I₂ Ψ) (Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal I₂ Ψ)) h3 (isOpenSubspace_self hV hv3)
    ⟨⊤, hV.top hv3⟩ ((hN.var A.F.var h3.1.1).2.2.2 A.F.G A.F.inv h3.1.2.1)
  have hk := hLK A (mulIdeal I₂ Ψ) F' c' pp hloc
  obtain ⟨φ, hφ, hφi⟩ := (hLI (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp)).2
  have hsm3 := hk.1 m s hcod hsm
  obtain ⟨I₄, h4, hiso, hstr⟩ := hSI (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) φ m s hφ (fun R hR h => (hφi R hR).1 h) hsm3.1 hsm3.2
  obtain ⟨⟨Z', hZ', hZ'eq⟩, _⟩ := hModelAsFrame A (mulIdeal I₂ Ψ) F' c' hloc hX' I₄ h4
  have hmem : ∀ R, R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space Ψ) R →
      R ∈ F'.X ∧ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space Z' := by
    intro R hR hs hpr
    have hMemCarrier : R ∈ F'.X := hX' ▸ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.mem_normalizedBlowup_mulIdeal_of_isPrincipalAt hV hI hN hN2 A h2 hΨ hR hpr
    refine ⟨hMemCarrier, ?_⟩
    rw [hZ'eq]
    exact hiso R hMemCarrier ((hφi R hMemCarrier).2 (isRegularWithNormalCrossings_congr (hk.2.2.2.1 R hMemCarrier).symm hs))
  refine ⟨Z', hZ', ?_, ?_⟩
  · intro z hzC
    have hz := hCL hzC
    obtain ⟨e2, R, hCn, hsnc, hpr⟩ :=
      _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.boundsMutually_and_exists_snc_center_of_modelBounds hPrincipalizationCalculus hI hN hP A hZ hΨ h1 h2 h1e h2o h2s h2e hz (hsee z hzC)
    obtain ⟨hMemCarrier, hRW⟩ := hmem R hCn.1 hsnc hpr
    have c := hPrincipalizationCalculus A z hz
    obtain ⟨C', hC'⟩ := isRegularWithNormalCrossings_congr (hk.2.2.2.1 R hMemCarrier).symm hsnc
    obtain ⟨⟨N, E, hpre⟩, _, _, hst⟩ := hBoundaryStrataProperties (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) φ hφ (fun R hR h => (hφi R hR).1 h)
    obtain ⟨ξ, hξ, hRξ⟩ := hst R hMemCarrier ((hφi R hMemCarrier).2 ⟨C', hC'⟩) C' hC'
    obtain ⟨a, ha, hli⟩ := hind z hzC
    have hm : ∀ l, ∃ mm ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, A.idealNorm (a l) z = z.v mm := fun l =>
      (c I₂ I₂ (a l) h2 h2 (ha l).1).2.2.2.2.2.1 R hCn ((c I₂ Z (a l) h2 hZ (ha l).1).1 e2.1 (ha l).2)
    choose mm hmm using hm
    have hli' : LinearIndependent ℚ fun l => Real.log (z.v (mm l)) := by
      have : (fun l => A.logNorm (a l) z) = fun l => Real.log (z.v (mm l)) := funext fun l => by
        show Real.log (A.idealNorm (a l) z) = _
        rw [(hmm l).2]
      rwa [this] at hli
    have hrk : s + 1 ≤ C'.r := card_le_latticeRank_of_linearIndependent_log hSn C' (NormalCrossingsModels.isEssentiallyFiniteType_of_mem_model hV (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup hN A h2) hCn.1) hC' z hCn.2 mm
      (fun l => ⟨(hmm l).1.1, (hmm l).1.2.1, by rw [hk.2.2.2.1 R hMemCarrier]; exact (hmm l).1.2.2⟩) hli'
    have hξtop : ξ ≠ ⊤ := (hSCut (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) φ N E ξ C'.r hpre hξ (by omega)).1
    have hξW : ξ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space Z' := by rw [hZ'eq]; exact hiso ξ hξ.1 hξ.2.1
    have hvW := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup hN A hZ'
    have hidl : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space Z') (closureIdeal ξ) := (hI.closure hvW hξW hξtop).1
    have hmod : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space Z') := ⟨Z', hZ'.1, rfl⟩
    have hcont := hTubeTopology.cont hmod hidl
    letI : TopologicalSpace (Desingularization.LogRegularModels.SeminormPoint k A.K) := A.F.normTopology
    obtain ⟨U, hUo, hUeq⟩ := (continuousOn_iff'.1 hcont) (Set.Iio 1) isOpen_Iio
    have hnorm : ∀ u ∈ A.F.link, ∀ Ru, Ru ∈ Desingularization.LogRegularModels.normalizedBlowup A.space Z' → u.HasCenter Ru →
        (Desingularization.LogRegularModels.idealNorm (Desingularization.LogRegularModels.normalizedBlowup A.space Z') (closureIdeal ξ) u < 1 ↔ Ru ≤ ξ) := by
      intro u hu Ru hRu hcu
      have hno := hP.norm_ops hvW hidl hidl ⟨Ru, hRu, hcu⟩
      have hle1 := hno.2.2.2.2.2.1
      have hiff := hno.2.2.2.2.2.2 Ru hRu hcu
      constructor
      · intro hlt
        by_contra hn
        have : Desingularization.LogRegularModels.idealNorm (Desingularization.LogRegularModels.normalizedBlowup A.space Z') (closureIdeal ξ) u = 1 := hiff.2 ⟨Ru.one_mem, fun h => absurd h hn⟩
        linarith
      · intro hle
        refine lt_of_le_of_ne hle1 fun heq => ?_
        exact ((hiff.1 heq).2 hle).2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩
    refine ⟨U, hUo, ?_, ?_⟩
    · have : z ∈ Desingularization.LogRegularModels.idealNorm (Desingularization.LogRegularModels.normalizedBlowup A.space Z') (closureIdeal ξ) ⁻¹' Set.Iio 1 ∩ A.F.link := ⟨(hnorm z hz R hRW hCn.2).2 hRξ, hz⟩
      rw [hUeq] at this
      exact this.1
    · rintro u ⟨huU, huL⟩
      have hin : u ∈ Desingularization.LogRegularModels.idealNorm (Desingularization.LogRegularModels.normalizedBlowup A.space Z') (closureIdeal ξ) ⁻¹' Set.Iio 1 ∩ A.F.link := by
        rw [hUeq]; exact ⟨huU, huL⟩
      obtain ⟨Ru, ⟨hRu, hcu⟩, _⟩ := hM.centre hmod huL.1
      have hle := (hnorm u huL Ru hRu hcu).1 hin.1
      have hRu4 : Ru ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X I₄ := hZ'eq ▸ hRu
      have hsu : Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal Ru :=
        isRegularWithNormalCrossings_congr (hk.2.2.2.2.1 I₄ Ru hRu4 h4.1.1) (hstr ξ C'.r (by omega) hξ Ru hRu4 hle)
      obtain ⟨R₃, hR₃, hd⟩ := (hN.var F'.var h4.1.1).2.1.1 Ru hRu4
      have hR₃' : R₃ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal I₂ Ψ) := hX' ▸ hR₃
      have hpr3 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isPrincipalAt_pullback_of_mem_normalizedBlowup_mulIdeal hV hI hN hN2 A h2 hΨ hR₃' (hP.cen_loc (Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels.hasCenter_of_dominates hcu hd))
      have hpru := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isPrincipalAt_pullback_of_hasCenter_of_dominates hI hP A hv3 hN h3 hR₃' hcu hd hpr3
      exact (hPrincipalizationCalculus A u huL Z' Z' Ψ hZ' hZ' hΨ).2.2.2.1 Ru ⟨hRu, hcu⟩ (isLogRegular_of_isRegularWithNormalCrossings hsu) hpru
  · intro w hw hs
    obtain ⟨e2, R, hCn, hsnc, hpr⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.boundsMutually_and_exists_snc_center_of_modelBounds hPrincipalizationCalculus hI hN hP A hZ hΨ h1 h2 h1e h2o h2s h2e hw hs
    have c := hPrincipalizationCalculus A w hw
    have e : A.BoundsMutually Z' I₂ w := (c Z' I₂ Z hZ' h2 hZ).2.2.2.2.1 R ⟨(hmem R hCn.1 hsnc hpr).2, hCn.2⟩ hCn
      (isLogRegular_of_isRegularWithNormalCrossings hsnc)
    exact ⟨(c Z' I₂ Z hZ' h2 hZ).1 e.1 e2.1, (c Z I₂ Z' hZ h2 hZ').1 e2.2 e.2⟩

end Desingularization.SemistableReduction.SingularLocusIdeals
