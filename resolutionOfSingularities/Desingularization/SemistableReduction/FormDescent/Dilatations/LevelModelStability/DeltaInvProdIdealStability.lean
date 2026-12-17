import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DeltaInvProductIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MulInvIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageGrading
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealDivision
import Desingularization.SemistableReduction.SncBlowups.DeltaIdealGeneratedByMinors
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.HIdealDivision
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.VerticalToricStructure.VerticalLocalToricProperties
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationGenerators
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.EtaleFlatnessRelation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.SpecialFiberDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ValuedFieldFoundations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.RankOneValuationDomination
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.InverseProductIdealStability
open Desingularization.SemistableReduction.LevelIdeals.DeltaIdealStable
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem deltaInvProdIdeal_isStable [Desingularization.PerfectBaseField kk] (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hRC : ResidueChartSpec g)
    (hLevelModelStrictStability : LevelModelStrictStability g) (hH : MonomialIdealsCoherentStable g) (hP : HIdealPrincipalOfPhiEqTop g) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
    {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'} {F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j}
    {c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X} (h : VerticalSetting A L 𝔰 G Y ξ φ) (hρ : IsResidueMap L ξ ρ) (hres : IsVerticalRestriction A L Y φ ρ F' c') {x : L.FormField} (hx : x ∈ monomialsAtPoint L ξ) :
    c'.IsStable F'.X (deltaInvProdIdeal Y ρ x) := by
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have aV := ChartAxioms.normalVarietyProperties kk
  have aI := ChartAxioms.idealSheafAxioms kk
  have aIc := ChartAxioms.integralClosureAxioms kk
  have aT := ChartAxioms.hasTorusPresentations kk
  have aK := ChartAxioms.coeffPreservationProperties kk
  have lB := hBL L.toDiscreteSubfieldOver
  have lI := hIL L.toDiscreteSubfieldOver
  obtain ⟨huq, hch⟩ := hRC A L 𝔰 G Y ξ φ K' ρ h hρ
  have hYY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y Y := ⟨subset_rfl, h.op.2⟩
  have hloc' : ∀ R' ∈ F'.X, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := fun R' hR' => Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isLocalSubalgebra_of_mem aB aV F'.var hR'
  have hlocY : ∀ R ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A₀, -, hA₀, -⟩ := h.op.2 R hR
    exact (lB.spec_iff.1 hA₀).1
  have hbel : ∀ R' ∈ F'.X, ∃ R, LiesOverLevelPoint Y ρ R' R := by
    intro R' hR'
    rw [hres.X_eq] at hR'
    obtain ⟨R, hb, -⟩ := hR'
    exact ⟨R, hb⟩
  have huq' : ∀ R' ∈ F'.X, ∀ R, LiesOverLevelPoint Y ρ R' R → ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R :=
    fun R' hR' R hb R₂ h2 => huq R' R₂ R (hloc' R' hR') h2 hb
  have hdq : ∀ R' ∈ F'.X, ∀ R, LiesOverLevelPoint Y ρ R' R →
      deltaInvProdIdeal Y ρ x R' = Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal R' (imageSet ρ ((fun h => h / x) '' monomialMultipleIdeal L ξ x R)) := by
    intro R' hR' R hb
    show Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal R' (deltaGenerators Y ρ x R') = _
    rw [deltaSet_eq_residueImage_div (huq' R' hR' R hb) hb x]
  have hξloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ := hlocY ξ h.memY
  obtain ⟨hxξ, hx0, -⟩ := id hx
  have hHx := hH A L 𝔰 G Y ξ φ h x hx
  have hdiv := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.hIdealDivMemBelow g A L 𝔰 G Y ξ φ h x hx
  have hxh : x ∈ monomialMultipleIdeal L ξ x ξ := ⟨hxξ, fun ν _ _ => Submodule.subset_span rfl⟩
  have hIdl : Desingularization.LogRegularModels.IsCoherentIdeal F'.X (deltaInvProdIdeal Y ρ x) := by
    apply aI.loc
    intro R' hR'
    have hR'r : R' ∈ normalizedResidueSpace Y ρ := hres.X_eq ▸ hR'
    obtain ⟨R, hb, -⟩ := id hR'r
    obtain ⟨O, hO, hRO, hOY⟩ := h.op.2 R hb.1
    have hOR : O ≤ R := (lB.spec_iff.1 hRO).2.1
    obtain ⟨hOξ, hNch, hNiff⟩ := hch O hO hOY (hOR.trans hb.2.1)
    obtain ⟨S, hSfin, -, -, hSgen⟩ := hHx.1 O hO hOY
    have hξO : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O := lB.spec_iff.2 ⟨hξloc, hOξ⟩
    have hSξ : (fun s => s / x) '' S ⊆ ξ := by
      rintro _ ⟨s, hs, rfl⟩
      exact hdiv ξ h.memY le_rfl s (by rw [hSgen ξ hξO]; exact Submodule.subset_span hs)
    set D := imageSet ρ ((fun s => s / x) '' S) with hD
    have hDfin : D.Finite := by
      have h1 : {f : ξ | (f : L.FormField) ∈ (fun s => s / x) '' S}.Finite :=
        (hSfin.image _).preimage (Subtype.val_injective.injOn)
      refine (h1.image fun f => ρ f).subset ?_
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf, rfl⟩
    set N := Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O) with hN
    have hgen : ∀ R'' ∈ Desingularization.LogRegularModels.spec N, deltaInvProdIdeal Y ρ x R'' = Desingularization.LogRegularModels.spanIn R'' (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal N D) := by
      intro R'' hR''
      obtain ⟨hX'', R₂, hR₂O, hb₂⟩ := (hNiff R'').1 hR''
      have hX''F : R'' ∈ F'.X := hres.X_eq ▸ hX''
      rw [hdq R'' hX''F R₂ hb₂, VerticalResolutionHypotheses.mulInvIdeal_eq_of_subset_span R'' (D₀ := D) ?_ ?_,
        Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.mulInvIdeal_eq_spanIn_of_isLocalizationOf (aB.spec_iff.1 hR'').2 hDfin]
      · refine VerticalResolutionHypotheses.imageSet_mono (Set.image_mono fun s hs => ?_)
        rw [hSgen R₂ hR₂O]; exact Submodule.subset_span hs
      · rintro z ⟨f, ⟨H, hH, hf⟩, rfl⟩
        have hH' : H ∈ Submodule.span R₂ S := by
          have h' := hH; rw [hSgen R₂ hR₂O] at h'; exact h'
        obtain ⟨hy', hy⟩ := exists_residue_mem_span_image hb₂.2.1 hb₂.2.2.1 hSξ (div_mem_span_image_div x hH')
        have : f = ⟨H / x, hy'⟩ := Subtype.ext hf.symm
        rw [this]; exact hy
    have hne : ∃ f ∈ Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal N D, f ≠ 0 := by
      have hsu : ∃ s ∈ S, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (s / x) := by
        by_contra hall
        push Not at hall
        have hsub : (fun s => s / x) '' S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
          rintro _ ⟨s, hs, rfl⟩
          exact ⟨hSξ ⟨s, hs, rfl⟩, hall s hs⟩
        have h1 : (1 : L.FormField) ∈ Submodule.span ξ ((fun s => s / x) '' S) := by
          have := div_mem_span_image_div (R := ξ) x (show x ∈ Submodule.span ξ S by have h' := hxh; rw [hSgen ξ hξO] at h'; exact h')
          rwa [div_self hx0] at this
        have h2 : (1 : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) := Submodule.span_mono hsub h1
        rw [lB.nonU_add hξloc] at h2
        exact h2.2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩
      obtain ⟨s, hs, hsu⟩ := hsu
      have hδ : ρ ⟨s / x, hsu.1⟩ ∈ D := ⟨⟨s / x, hsu.1⟩, ⟨s, hs, rfl⟩, rfl⟩
      have hδ0 : ρ ⟨s / x, hsu.1⟩ ≠ 0 := (VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ _).2 hsu
      have hfrac : ∀ z : K', ∃ a ∈ N, ∃ b ∈ N, b ≠ 0 ∧ z = a / b := by
        intro z
        obtain ⟨a, ha, b, hb, hb0, e⟩ := isFrac_residueImage_of_isLocalization hρ hOξ z
        exact ⟨a, Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _ ha, b, Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _ hb, hb0, e⟩
      obtain ⟨β, -, hβ0, hβ⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.exists_common_denominator hfrac hDfin.toFinset
      refine ⟨β * ρ ⟨s / x, hsu.1⟩, Submodule.subset_span ⟨_, hδ, β, fun δ' h' => hβ δ' (hDfin.mem_toFinset.2 h'), rfl⟩,
        mul_ne_zero hβ0 hδ0⟩
    exact ⟨N, Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal N D, hNch, (hNiff R').2 ⟨hR'r, R, hRO, hb⟩,
      ⟨Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.mulInvIdeal_subset N D, hgen⟩, hne⟩
  have hInv : F'.G.IsInvariantIdeal F'.X (deltaInvProdIdeal Y ρ x) := by
    refine (aT.invIdl_iff c'.isTor F'.inv hIdl).2 fun R' hR' => ?_
    obtain ⟨R, hb⟩ := hbel R' hR'
    exact preservesCoeffs_deltaInvProdIdeal_of_inducesReducedPresentation hLevelModelStrictStability hH h hx (huq' R' hR' R hb) hb (Or.inl rfl) hres.tor (aT.keeps_sp c'.isTor F'.inv R' hR')
  have hunit : ∀ R' ∈ F'.X, (1 : K') ∈ F'.π R' → (1 : K') ∈ deltaInvProdIdeal Y ρ x R' := by
    intro R' hR' h1
    obtain ⟨R, hb⟩ := hbel R' hR'
    rw [hres.π_eq R' hR', VerticalResolutionHypotheses.residueIdeal_eq_spanIn_imageSet (huq' R' hR' R hb) hb φ] at h1
    obtain ⟨g₀, hg⟩ := h.phiP R hb.1
    have hg₀R : g₀ ∈ R := (lI.at_pt hYY h.phiI hb.1).1 (by rw [hg]; exact Submodule.subset_span rfl)
    have hg₀ξ : g₀ ∈ ξ := hb.2.1 hg₀R
    rw [hg, VerticalResolutionHypotheses.spanIn_imageSet_span_eq hb.2.1 hb.2.2.1 (Set.singleton_subset_iff.2 hg₀R)] at h1
    have hsing : imageSet ρ {g₀} = {ρ ⟨g₀, hg₀ξ⟩} := by
      ext z
      constructor
      · rintro ⟨f, hf, rfl⟩
        have : f = ⟨g₀, hg₀ξ⟩ := Subtype.ext hf
        rw [this]; rfl
      · rintro rfl
        exact ⟨⟨g₀, hg₀ξ⟩, rfl, rfl⟩
    rw [hsing] at h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    have hr' : (r : K') * ρ ⟨g₀, hg₀ξ⟩ = 1 := hr
    have hρg0 : ρ ⟨g₀, hg₀ξ⟩ ≠ 0 := by intro e; rw [e, mul_zero] at hr'; exact zero_ne_one hr'
    have hUR' : Desingularization.LogRegularModels.IsUnitIn R' (ρ ⟨g₀, hg₀ξ⟩) :=
      ⟨hb.2.2.1 (VerticalResolutionHypotheses.mem_imageSubalgebra _ hg₀R), hρg0, by rw [← eq_inv_of_mul_eq_one_left hr']; exact r.2⟩
    have hU := VerticalResolutionHypotheses.isUnitIn_of_isUnitIn_residueMap hρ (hlocY R hb.1) hb.2.1 hb.2.2 ⟨g₀, hg₀ξ⟩ hg₀R hUR'
    have h1φ : (1 : L.FormField) ∈ φ R := by
      rw [hg]
      refine Submodule.mem_span_singleton.2 ⟨⟨g₀⁻¹, hU.2.2⟩, ?_⟩
      show g₀⁻¹ * g₀ = 1
      exact inv_mul_cancel₀ hU.2.1
    obtain ⟨h₀, hh₀, hu₀, hdv⟩ := hP A L 𝔰 G Y ξ φ h x hx R hb.1 hb.2.1 h1φ
    rw [hdq R' hR' R hb]
    set w₀ : ξ := ⟨h₀ / x, hu₀.1⟩ with hw₀
    have hρw : ρ w₀ ≠ 0 := (VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ w₀).2 hu₀
    have hh0 : h₀ ≠ 0 := by
      intro e; apply hu₀.2.1; rw [e, zero_div]
    refine Submodule.subset_span ⟨ρ w₀, ⟨w₀, ⟨h₀, hh₀, rfl⟩, rfl⟩, (ρ w₀)⁻¹, ?_, (inv_mul_cancel₀ hρw).symm⟩
    rintro _ ⟨f, ⟨H, hH, hf⟩, rfl⟩
    have hHR : H / h₀ ∈ R := hdv H hH
    have e : f = ⟨H / h₀, hb.2.1 hHR⟩ * w₀ := by
      apply Subtype.ext
      show (f : L.FormField) = H / h₀ * (h₀ / x)
      rw [← hf]
      field_simp
    rw [e, map_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hρw, mul_one]
    exact hb.2.2.1 (VerticalResolutionHypotheses.mem_imageSubalgebra _ hHR)
  have hCos : Desingularization.LogRegularModels.IsCosupportedIn F'.X (deltaInvProdIdeal Y ρ x) (Desingularization.LogRegularModels.pullback F'.X F'.π) := by
    intro R' hR'
    rw [aI.pull_self F'.var F'.idl hR']
    exact Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem aB aV F'.var hIdl F'.idl hunit R' hR'
  have hFam : ∀ m' ∈ c'.M, m'.IsStable F'.X (deltaInvProdIdeal Y ρ x) := by
    intro m' hm' R' hR' p' hp' f hf d
    obtain ⟨R, p, hb, hp, hind⟩ := hres.up R' hR' m' hm' p' hp'
    have hk := preservesCoeffs_deltaInvProdIdeal_of_inducesReducedPresentation hLevelModelStrictStability hH h hx (huq' R' hR' R hb) hb hp hind (Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.preservesCoeffs_of_mem_presentationsAt aB aV aK F'.var m' hR' hp')
    exact aIc.span.2.2.1 (Submodule.subset_span (hk f hf d))
  exact ⟨⟨hIdl, hInv, hCos⟩, hFam⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.InverseProductIdealStability
