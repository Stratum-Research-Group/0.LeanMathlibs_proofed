import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StrataSeparation
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GoodLocusLevelModel
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodBlowupAtEveryLevel
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ClosureIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelPoints
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormValuationHypotheses
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodMonomialBlowup
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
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
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem separationExists_of_normalizedBlowupLogSmooth (hB : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hI : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation)
    (hN : NormalizedBlowupAtEveryLevel g) (hO : GroundValuationHypotheses g) (h2i : MonomialClosureAtLogSmoothPoint g) (h2iii : CutOfMinimalStratum g) (h2iv : MemGoodLocusOfUnitRadius g) (hInv : InvariantCoverOfLevelModel g)
    (hT : NormalizedBlowupIsLevelModel g) (hK : LevelModelStrictStability g) (hBlowupLogSmooth : NormalizedBlowupLogSmooth g) : SeparationExists g := by
  intro A L φs hL hG D ξ 𝔰 hD1 hD2 hξ hξD hξ3 hs hlg
  have hB := hB L.toDiscreteSubfieldOver
  have hV := hV L.toDiscreteSubfieldOver
  have hI := hI L.toDiscreteSubfieldOver
  have hN := hN L
  have hKs := hK A L 𝔰 hL hs.mod
  have hunit1 : ∀ S : Subalgebra L.valuation.integer L.FormField, (1 : L.FormField) ∉ nonunitsIn S := fun S h => h.2 ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩
  have hW0 : IsSeparatedVariety (L.formSpace A.variety) := hL.var
  have hW0o := isOpenIn_self L hV hW0
  have hφI : IsCoherentIdealSheaf (L.formSpace A.variety) φs := hG.mod.idl
  have h1I : IsCoherentIdealSheaf (L.formSpace A.variety) (unitIdeal (vk := L.valuation)) := isCoherentIdealSheaf_one L hI hφI
  have hX1v := hN.var hW0 hs.mod.idl
  have hX1 : IsSeparatedVariety (levelModel A L 𝔰) := hX1v.1
  have hX1o := isOpenIn_self L hV hX1
  have hOv1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver (levelModel A L 𝔰) (L.formSpace A.variety) := hX1v.2.1.1
  have hφ1I : IsCoherentIdealSheaf (levelModel A L 𝔰) (pullback (L.formSpace A.variety) φs) := (hI.pull_idl hW0 hX1o hOv1 hφI).1
  have hφsub : ∀ S ∈ L.formSpace A.variety, φs S ⊆ S := fun S hS => (hI.at_pt hW0o hφI hS).1
  have hGX1 : ∀ S ∈ goodLocus A L φs, S ∈ levelModel A L 𝔰 := fun S hS => mem_levelModel_of_mem_goodLocus hV hI hN hL hs.mod hs.one hS
  have hDf : D.Finite := hG.fin.subset (fun x hx => hD1 x hx)
  obtain ⟨l, hl⟩ : ∃ l : List (Subalgebra L.valuation.integer L.FormField), ∀ x, x ∈ l ↔ x ∈ D := ⟨hDf.toFinset.toList, fun x => by simp⟩
  have hstr : ∀ ξ' ∈ l, IsStratum A L φs ξ' := fun ξ' h => hD1 ξ' ((hl ξ').1 h)
  have hne : ∀ ξ' ∈ l, ξ' ≠ ⊤ := fun ξ' h htop => (hstr ξ' h).2.1.2 ⟨uniformizerForm_mem_integerSubalgebra L ξ', uniformizerForm_ne_zero L, by rw [htop]; exact Algebra.mem_top⟩
  have hσI : IsCoherentIdealSheaf (levelModel A L 𝔰) (closureProdIdeal l) := isCoherentIdealSheaf_closureIdealProd hI l (isCoherentIdealSheaf_one L hI hφ1I)
    (fun ξ' h => isCoherentIdealSheaf_closureIdeal_over_subfield L.toDiscreteSubfieldOver hX1 (hGX1 ξ' (hstr ξ' h).1) (hne ξ' h))
  have hσmono : ∀ S ∈ levelModel A L 𝔰, IsMonomialAt L (closureProdIdeal l) S := by
    intro S hS
    by_cases hb : ∃ ξ' ∈ l, S ≤ ξ'
    · obtain ⟨ξ', h', hle⟩ := hb
      have hlgS := hlg ξ' ((hl ξ').1 h') S hS hle
      exact isMonomialIdeal_closureIdealProd l (uniformizerIdeal_subset L S) (fun ξ'' h'' => h2i A L φs 𝔰 hL hG hs ξ'' (hstr ξ'' h'') S hS hlgS)
    · push Not at hb
      exact isMonomialIdeal_of_one_mem (uniformizerIdeal_subset L S) (closureIdealProd_subset l S) (span_closureIdealProd_subset l S) (one_mem_closureIdealProd l hb)
  have hσS : IsStrictlyStable A L (levelModel A L 𝔰) (closureProdIdeal l) := hKs.2.1 _ _ subset_rfl hσmono
  have hφ1S : IsStrictlyStable A L (levelModel A L 𝔰) (pullback (L.formSpace A.variety) φs) := isStrictlyStable_levelModel_pullback hV hN hO hK hL h1I hs.mod hG.mod.sst
  have hφ1π : ContainsUniformizerPow L (levelModel A L 𝔰) (pullback (L.formSpace A.variety) φs) := containsUniformizerPow_pullback L hG.mod.pow hOv1
  have hφ1mono : ∀ S ∈ levelModel A L 𝔰, IsMonomialAt L (pullback (L.formSpace A.variety) φs) S := by
    intro S hS
    obtain ⟨g0, hg0⟩ := hs.pr S hS
    obtain ⟨n, hn⟩ := hφ1π
    exact isMonomialIdeal_of_principal_of_pow_mem (π := L.uniformizerIdeal) (p := L.uniformizerForm) rfl (uniformizerForm_mem_integerSubalgebra L S) (uniformizerForm_ne_zero L) (pullback_subset L hφsub S) hg0 (hn S hS)
  set 𝔍 : IdealSheaf L.valuation L.FormField := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd (closureProdIdeal l) (pullback (L.formSpace A.variety) φs) with h𝔍
  have h𝔍I : IsCoherentIdealSheaf (levelModel A L 𝔰) 𝔍 := (hI.ops hσI hφ1I).2.1
  have h𝔍π : ContainsUniformizerPow L (levelModel A L 𝔰) 𝔍 := by
    obtain ⟨n, hn⟩ := hφ1π
    exact ⟨n, fun R hR => subset_span (Or.inr (hn R hR))⟩
  have h𝔍S : IsStrictlyStable A L (levelModel A L 𝔰) 𝔍 := (hKs.2.2.1 _ _ _ subset_rfl hσS hφ1S).2
  have h𝔍mono : ∀ S ∈ levelModel A L 𝔰, IsLogChartPoint L (levelModel A L 𝔰) S → IsMonomialAt L 𝔍 S := fun S hS _ => isMonomialIdeal_add (hσmono S hS) (hφ1mono S hS)
  obtain ⟨𝔰₂, d, hm2, hX2eq, hpull2, -⟩ := hT A L 𝔰 hL hs.mod (levelModel A L 𝔰) 𝔍 hX1o h𝔍I h𝔍π h𝔍S
  have hcu : ∀ R ∈ levelModel A L 𝔰, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (levelModel A L 𝔰) 𝔍 R = 𝔍 R := by
    intro R hR
    ext f
    exact ⟨fun h => h.2 R hR le_rfl, fun hf => ⟨(hI.at_pt hX1o h𝔍I hR).1 hf, fun R' hR' hle => by
      rw [hI.gen hX1 h𝔍I hR hR' hle]; exact subset_span hf⟩⟩
  have hX2 : levelModel A L 𝔰₂ = normalizedBlowup (levelModel A L 𝔰) 𝔍 := hX2eq.trans (hN.congr hcu)
  have hX2v := hN.var hW0 hm2.idl
  have hX2v' := hN.var hX1 h𝔍I
  have hX2var : IsSeparatedVariety (levelModel A L 𝔰₂) := hX2v.1
  have hX2o := isOpenIn_self L hV hX2var
  have hOverFormSpace : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver (levelModel A L 𝔰₂) (L.formSpace A.variety) := hX2v.2.1.1
  have hOverLevelModel : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver (levelModel A L 𝔰₂) (levelModel A L 𝔰) := by rw [hX2]; exact hX2v'.2.1.1
  have hloc2 : ∀ R ∈ levelModel A L 𝔰₂, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := fun R hR => isLocal_of_mem L hB hV hX2var hR
  have hpp : ∀ R ∈ levelModel A L 𝔰₂, pullback (levelModel A L 𝔰) (pullback (L.formSpace A.variety) φs) R = pullback (L.formSpace A.variety) φs R :=
    fun R hR => hI.pull_pull hW0 hX1 hOv1 (hloc2 R hR) (hOverLevelModel R hR)
  have hone2 : ∀ S ∈ goodLocus A L φs, (1 : L.FormField) ∈ 𝔰₂ S := by
    intro S hS
    rw [← hI.pull_self hW0 hm2.idl hS.1, hpull2 S (hGX1 S hS)]
    have h1s : (1 : L.FormField) ∈ pullback (L.formSpace A.variety) 𝔰 S := by rw [hI.pull_self hW0 hs.mod.idl hS.1]; exact hs.one S hS
    have h1p : (1 : L.FormField) ∈ idealPow (pullback (L.formSpace A.variety) 𝔰) d S := by
      have h' := Submodule.pow_mem_pow (Submodule.span S (pullback (L.formSpace A.variety) 𝔰 S)) (Submodule.subset_span h1s : (1 : L.FormField) ∈ Submodule.span S _) d
      rw [one_pow] at h'; exact h'
    have h1J : (1 : L.FormField) ∈ 𝔍 S := subset_span (Or.inr (by rw [hI.pull_self hW0 hφI hS.1]; exact hS.2))
    exact subset_span ⟨1, h1p, 1, h1J, (mul_one 1).symm⟩
  have hGX2 : ∀ S ∈ goodLocus A L φs, S ∈ levelModel A L 𝔰₂ := fun S hS => mem_levelModel_of_mem_goodLocus hV hI hN hL hm2 hone2 hS
  have hpr2 : ∀ S ∈ levelModel A L 𝔰₂, IsPrincipalAt (pullback (L.formSpace A.variety) φs) S := fun S hS => by
    obtain ⟨a, ha⟩ := isPrincipalAt_pullback L hB hV hI hX1 hX2var hOverLevelModel hs.pr hS
    exact ⟨a, by rw [← hpp S hS]; exact ha⟩
  have gmod2 : GoodLocusModel A L φs 𝔰₂ := ⟨hm2, hone2, hpr2⟩
  have hσ2I : IsCoherentIdealSheaf (levelModel A L 𝔰₂) (pullback (levelModel A L 𝔰) (closureProdIdeal l)) := (hI.pull_idl hX1 hX2o hOverLevelModel hσI).1
  have hφ2I : IsCoherentIdealSheaf (levelModel A L 𝔰₂) (pullback (L.formSpace A.variety) φs) := (hI.pull_idl hW0 hX2o hOverFormSpace hφI).1
  have hσ2S : IsStrictlyStable A L (levelModel A L 𝔰₂) (pullback (levelModel A L 𝔰) (closureProdIdeal l)) := hKs.2.2.2.1 𝔰₂ _ hm2 hOverLevelModel hσS
  have hφ2S : IsStrictlyStable A L (levelModel A L 𝔰₂) (pullback (L.formSpace A.variety) φs) := isStrictlyStable_levelModel_pullback hV hN hO hK hL h1I hm2 hG.mod.sst
  have hInv2 := (hInv A L 𝔰₂ hL hm2).2
  have hAp := hInv2 _ _ hσ2I hφ2I hσ2S hφ2S
  have hAm := hInv2 _ _ hφ2I hσ2I hφ2S hσ2S
  have hops : ∀ R ∈ levelModel A L 𝔰₂, pullback (levelModel A L 𝔰) 𝔍 R = span R (pullback (levelModel A L 𝔰) (closureProdIdeal l) R ∪ pullback (L.formSpace A.variety) φs R) := by
    intro R hR
    rw [← hpp R hR]
    exact (hI.pull_ops (I := closureProdIdeal l) (J := pullback (L.formSpace A.variety) φs) hX1 (hloc2 R hR) (hOverLevelModel R hR)).2.1
  have hlgOver : ∀ R ∈ levelModel A L 𝔰₂, ∀ R1 ∈ levelModel A L 𝔰, Dominates R R1 → (1 : L.FormField) ∉ closureProdIdeal l R1 → IsLogChartPoint L (levelModel A L 𝔰₂) R := by
    intro R hR R1 hR1 hdom h1
    obtain ⟨ξ', hξ'l, hle⟩ := exists_le_of_one_not_mem_closureIdealProd l h1
    have h' := isLogChartPoint_blowup_of_dominates_over_base L hBlowupLogSmooth hB hV hX1 h𝔍I h𝔍π h𝔍mono hR1 (hlg ξ' ((hl ξ').1 hξ'l) R1 hR1 hle) (by rw [← hX2]; exact hR) hdom
    rwa [← hX2] at h'
  have hnotp : ∀ ξ' ∈ D, ∀ R ∈ levelModel A L 𝔰₂, R ≤ ξ' →
      R ∉ {S ∈ levelModel A L 𝔰₂ | pullback (L.formSpace A.variety) φs S ⊆ pullback (levelModel A L 𝔰) (closureProdIdeal l) S} := by
    rintro ξ' hξ' R hR hle ⟨-, hsub⟩
    have hξ'G := (hD1 ξ' hξ').1
    have hlocξ := isLocal_of_mem L hB hV hX1 (hGX1 ξ' hξ'G)
    have hNξ : span ξ' (nonunitsIn ξ') ⊆ nonunitsIn ξ' := (hB.nonU_add hlocξ).le
    obtain ⟨R1, hR1, hd1⟩ := hOverLevelModel R hR
    have hσn : pullback (levelModel A L 𝔰) (closureProdIdeal l) R ⊆ nonunitsIn ξ' := by
      rw [hI.pull_at hX1 hR1 (hloc2 R hR) hd1]
      intro x hx
      exact hNξ (mem_span_of_le_of_mem hle (span_subset_of_subset_span (fun y hy => subset_span (closureIdealProd_subset_nonunitsIn l ((hl ξ').2 hξ') (hd1.1.trans hle) hNξ hy)) hx))
    obtain ⟨R0, hR0, hd0⟩ := hOverFormSpace R hR
    have h1 : (1 : L.FormField) ∈ φs ξ' := hξ'G.2
    rw [hI.gen hW0 hφI hR0 hξ'G.1 (hd0.1.trans hle)] at h1
    exact hunit1 ξ' (hNξ (span_mono (fun y hy => hσn (hsub (mem_pullback_of_dominates L hR0 hd0 hy))) h1))
  have hξX1 := hGX1 ξ hξ.1
  have hξX2 := hGX2 ξ hξ.1
  have hξAp : ξ ∈ {S ∈ levelModel A L 𝔰₂ | pullback (L.formSpace A.variety) φs S ⊆ pullback (levelModel A L 𝔰) (closureProdIdeal l) S} := by
    refine ⟨hξX2, ?_⟩
    have h1 : (1 : L.FormField) ∈ pullback (levelModel A L 𝔰) (closureProdIdeal l) ξ :=
      mem_pullback_of_dominates L hξX1 (dominates_self ξ) (one_mem_closureIdealProd l (fun ξ' h' hle => hξD (hD2 ξ' ((hl ξ').1 h') ξ hξ hle)))
    exact (pullback_subset L hφsub ξ).trans (subset_span_of_one_mem h1)
  refine ⟨𝔰₂, {S ∈ levelModel A L 𝔰₂ | pullback (L.formSpace A.variety) φs S ⊆ pullback (levelModel A L 𝔰) (closureProdIdeal l) S},
    {S ∈ levelModel A L 𝔰₂ | pullback (levelModel A L 𝔰) (closureProdIdeal l) S ⊆ pullback (L.formSpace A.variety) φs S}, pullback (levelModel A L 𝔰) 𝔍, ⟨gmod2, ?_, hAm.1, ?_, hnotp, ?_, ?_, ?_⟩⟩
  · ext R
    refine ⟨fun hR => ?_, fun h => h.elim (·.1) (·.1)⟩
    obtain ⟨g0, hg0⟩ := hX2v'.2.2.1 R (by rw [← hX2]; exact hR)
    obtain ⟨n, hn⟩ := containsUniformizerPow_pullback L h𝔍π hOverLevelModel
    have hg00 : g0 ≠ 0 := by
      rintro rfl
      have hpn : L.uniformizerForm ^ n ∈ span R {(0 : L.FormField)} := by rw [← hg0]; exact hn R hR
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hpn
      rw [smul_zero] at hc
      exact pow_ne_zero n (uniformizerForm_ne_zero L) hc.symm
    rw [hops R hR] at hg0
    obtain ⟨t, ht, -, hts⟩ := hB.gen_of_princ (hloc2 R hR) hg00 hg0
    rcases ht with ht | ht
    · exact Or.inl ⟨hR, fun x hx => span_subset_of_subset_span (Set.singleton_subset_iff.2 ht) (by rw [← hts]; exact subset_span (Or.inr hx))⟩
    · exact Or.inr ⟨hR, fun x hx => span_subset_of_subset_span (Set.singleton_subset_iff.2 ht) (by rw [← hts]; exact subset_span (Or.inl hx))⟩
  · intro R hR
    refine isLogChartPoint_of_isOpenIn L hB hV ?_ hAm.1 hR
    by_cases h1 : (1 : L.FormField) ∈ pullback (L.formSpace A.variety) φs R
    · have hRG := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mem_goodLocus_of_one_mem_pullback hB hV hI hN hL hφI hm2 hone2 hR.1 h1
      exact isLogChartPoint_mono L (hG.lg R hRG) (fun S hS => hGX2 S hS)
    · obtain ⟨R1, hR1, hd1⟩ := hOverLevelModel R hR.1
      exact hlgOver R hR.1 R1 hR1 hd1 (fun h => h1 (hR.2 (mem_pullback_of_dominates L hR1 hd1 h)))
  · have hApX : {S ∈ levelModel A L 𝔰₂ | pullback (L.formSpace A.variety) φs S ⊆ pullback (levelModel A L 𝔰) (closureProdIdeal l) S} ⊆ levelModel A L 𝔰₂ := fun S hS => hS.1
    obtain ⟨s⟩ := nonempty_formModel_of_isCoveredByFormCharts L A.variety A.F.var hL.cov
    have hPts := formModelPoints kk g A.K A.variety L s A.F.var
    refine ⟨hL, hm2, ⟨(hI.unit_open hW0o hφI).1, hone2, hG.lg, hG.hor, ?_⟩, hAp.1, hAp.2, hξAp, hξ.1, ⟨hξ.2.1, hξ.2.2⟩,
      isStrictlyStable_closureIdeal_of_maximalIdeal_monomial hK hL hm2 hξX2 hξ.2.2 hApX, fun A' hA' hAY => hφ2I A' hA' (hAY.trans hApX), fun R hR => hpr2 R hR.1,
      fun S hS => hφ2S S hS.1, ?_, ?_, ?_, ?_⟩
    · intro S hS hvS
      have hS𝒳 : S ∈ s.𝒳 := by obtain ⟨R, hR, rfl⟩ := hS.1; exact s.sub R hR
      obtain ⟨R, hRX, hvert, hSR⟩ := hPts.2 S hS𝒳 hvS
      exact ⟨R, hRX, (hG.good R hRX).2 (by rw [← hSR]; exact hS), hPts.1 R hRX hvert, hSR.symm⟩
    · obtain ⟨n, hn⟩ := containsUniformizerPow_pullback L hG.mod.pow hOverFormSpace
      exact ⟨n, fun S hS => hn S hS.1⟩
    · rw [hI.pull_self hW0 hφI hξ.1.1]; exact hξ.1.2
    · intro R hR hle h1
      have hRG := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mem_goodLocus_of_one_mem_pullback hB hV hI hN hL hφI hm2 hone2 hR.1 h1
      refine ⟨hRG, h2iii A L φs hL hG ξ hξ R hRG hle (fun ξ'' hs'' h1'' h2'' => ?_)⟩
      by_contra hne'
      exact hnotp ξ'' (hξ3 ξ'' hs'' h2'' hne') R hR.1 h1'' hR
    · intro R hR hle h1 m hm i hiR t ht hU
      have hvR : IsInClosedFiber L R := ⟨uniformizerForm_mem_integerSubalgebra L R, fun hu => hξ.2.1.2 ⟨hle hu.1, hu.2.1, hle hu.2.2⟩⟩
      have hRG := h2iv A L φs 𝔰₂ hL hG gmod2 R hR.1 hvR m hm i hiR t ht hU
      exact h1 (by rw [hI.pull_self hW0 hφI hRG.1]; exact hRG.2)
  · refine ⟨fun A' hA' hAY => (hI.pull_idl hX1 hX2o hOverLevelModel h𝔍I).1 A' hA' (hAY.trans fun S hS => hS.1),
      fun R hR => hX2v'.2.2.1 R (by rw [← hX2]; exact hR.1), fun S hS => (hKs.2.2.2.1 𝔰₂ 𝔍 hm2 hOverLevelModel h𝔍S) S hS.1, ?_, ?_⟩
    · intro R hR
      rw [← hpp R hR.1]
      exact pullback_subset_pullback L (fun S _ x hx => subset_span (Or.inr hx)) R
    · intro R hR h1
      obtain ⟨R1, hR1, hd1⟩ := hOverLevelModel R hR.1
      refine isLogChartPoint_of_isOpenIn L hB hV (hlgOver R hR.1 R1 hR1 hd1 (fun h => h1 (mem_pullback_of_dominates L hR1 hd1 (subset_span (Or.inl h))))) hAp.1 hR
  · intro R hR hRm
    rw [hops R hR.1]
    exact span_subset_of_subset_span (W := {f | ∃ S ∈ L.formSpace A.variety, Dominates R S ∧ f ∈ φs S}) (Set.union_subset hRm.2 (fun x hx => hx))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
