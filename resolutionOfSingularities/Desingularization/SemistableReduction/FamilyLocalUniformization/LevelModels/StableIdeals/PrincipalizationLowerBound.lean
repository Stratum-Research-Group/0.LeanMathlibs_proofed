import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ValuativeCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.UniformizerPowerIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Submodule
universe u
variable {kk : Type u} [Field kk]

theorem lowerBound_of_principalizationRelationProperties (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StandingHypotheses g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hC : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE)
    (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hTo : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) (hE : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends g.vE) (hPrincipalizationRelationProps : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EquivalentUnitIdealOfSemistableCenterOnLogBlowup g := by
  rintro A s hs z hz ⟨R₀', hR₀', hc₀, hg₀⟩ V' ⟨m, hmI, hmM, rfl⟩ R hR hcR hRV' hsnc
  have h1 : A.IsStableIdeal A.unitIdeal := (hPrincipalizationRelationProps A z hz s s s hs hs hs).2.2.2.2.2.2.1
  have hn1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety A.unitIdeal = A.variety := (hPrincipalizationRelationProps A z hz s s s hs hs hs).2.2.2.2.2.2.2
  have hW : A.F.IsAdmissibleBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety A.unitIdeal) := ⟨A.unitIdeal, h1.1, rfl⟩
  have hpi : ∀ S ∈ A.variety, A.boundaryIdeal S = A.F.π S := fun S hS => hI.pull_self A.F.var A.F.idl hS
  have hset : {S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety A.unitIdeal | HasLogCoordinates A.boundaryIdeal S} = {S ∈ A.variety | HasLogCoordinates A.F.π S} := by
    rw [hn1]
    ext S
    constructor
    · rintro ⟨hS, hg⟩
      refine ⟨hS, ?_⟩
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates at hg ⊢
      rw [hpi S hS] at hg
      exact hg
    · rintro ⟨hS, hg⟩
      refine ⟨hS, ?_⟩
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates at hg ⊢
      rw [hpi S hS]
      exact hg
  obtain ⟨oG, iG, -⟩ := H.go A.K A.j A.F _ hW
  rw [hset] at oG iG
  have hne : ({S ∈ A.variety | HasLogCoordinates A.F.π S} : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE A.K).Nonempty := ⟨R₀', hR₀', hg₀⟩
  have si : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsStrictlyStable A.c {S ∈ A.variety | HasLogCoordinates A.F.π S} m := by
    refine ⟨hmI, fun S hS p hp => ?_⟩
    have kR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ S := (hC.isEquivariant_and_isEquivariant_blowup A.c A.F.var A.F.inv ⟨h1.1.1, h1.1.2.1, h1.2⟩).1 S hS.1 p hp
    have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S := by
      obtain ⟨⟨t, -, -, sch, seq⟩, -⟩ := A.F.var
      have hS' : S ∈ A.F.X := hS.1
      rw [seq] at hS'
      simp only [Set.mem_iUnion] at hS'
      obtain ⟨B, hB, hStableB⟩ := hS'
      exact ⟨B, sch B hB, hStableB⟩
    have sc := (hC.mono_eqv A.c (H.sm A.K A.j A.F) (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.isOpenSubspace_of_subset A.F.inv subset_rfl) A.F.inv S hpt
      ⟨S, hS.1, le_rfl, subset_rfl⟩ p hp kR).2
    intro f hf
    rw [hmM S hS] at hf ⊢
    refine hK.kspan p.τ kR (fun x hx => ?_) f hf
    obtain ⟨u, hu, -, e⟩ := sc x hx.2
    intro d
    rw [e, MvPowerSeries.coeff_C_mul, mul_comm]
    exact Submodule.smul_mem _ (⟨MvPowerSeries.coeff d u, hu d⟩ : S) (subset_span hx)
  have co : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn {S ∈ A.variety | HasLogCoordinates A.F.π S} m A.boundaryIdeal := by
    intro S hS
    obtain ⟨B, chB, hStableB, sub⟩ := oG.2 S hS
    obtain ⟨T, -, -, ⟨f, hfT, f0⟩, e⟩ := hmI B chB sub
    have hf : f ∈ m S := by rw [e S hStableB]; exact subset_span hfT
    obtain ⟨m₀, hm₀⟩ : (m S ∩ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials A.boundaryIdeal S).Nonempty := by
      by_contra hne'
      rw [Set.not_nonempty_iff_eq_empty] at hne'
      rw [hmM S hS, hne'] at hf
      simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span] at hf
      exact f0 hf
    intro x hx
    obtain ⟨xR, n, hn⟩ := hm₀.2.2.2 hx
    exact ⟨xR, n, span_mono (Set.singleton_subset_iff.2 hm₀.1) hn⟩
  obtain ⟨I', d, sI', eN, eP⟩ := hE A A.unitIdeal _ m h1 oG hne si co
  have qM : A.F.IsAdmissibleIdeal {S ∈ A.variety | HasLogCoordinates A.F.π S} m :=
    ⟨hmI, (hTo.invIdl_iff A.c.isTor iG hmI).2 (fun S hS => si.2 S hS _ (Or.inl rfl)), co⟩
  obtain ⟨-, eC⟩ := H.cu A.K A.j A.F _ _ m hW oG hne iG qM
  have hRI' : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety I' := by
    obtain ⟨R₁, h1', x, hx, x0, B, hB, s', dm⟩ := hRV'
    rw [eN]
    exact ⟨R₁, oG.1 h1', x, (eC R₁ h1').symm ▸ hx, x0, B, (eC R₁ h1').symm ▸ hB, s', dm⟩
  obtain ⟨R₀, C⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.exists_hasUniqueCenterIn H hz.1
  obtain rfl : R₀' = R₀ := C.uniq R₀' hR₀' hc₀
  have cen1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.IsCenterInBlowup A.F A.unitIdeal z R₀' := ⟨by rw [hn1]; exact C.mem, C.cen⟩
  have cenI' : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.IsCenterInBlowup A.F I' z R := ⟨hRI', hcR⟩
  have gd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R₀' := by
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates at hg₀ ⊢
    rw [hpi R₀' hR₀']
    exact hg₀
  have hRV : R₀' ∈ {S ∈ A.variety | HasLogCoordinates A.F.π S} := ⟨hR₀', hg₀⟩
  have eq : Submodule.span R₀' (I' R₀') = Submodule.span R₀' (A.unitIdeal R₀') ^ d * Submodule.span R₀' (m R₀') := by
    have := congrArg (Submodule.span R₀') (eP R₀' hRV)
    rwa [C.pullback_eq_span cen1.2 (C.le_of_center cen1), span_span, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_idealMul le_rfl, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_idealPow le_rfl, C.pullback_eq_span cen1.2 (C.le_of_center cen1), span_span] at this
  have mM : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.IsMonomialSubmodule A.boundaryIdeal R₀' (Submodule.span R₀' (m R₀')) :=
    ⟨_, Set.inter_subset_right, SetLike.coe_injective ((Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_apply_eq_of_isCoherentIdealSheaf iG hmI hRV).trans (hmM R₀' hRV))⟩
  have mono : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.IsMonomialSubmodule A.boundaryIdeal R₀' (Submodule.span R₀' (I' R₀')) := by
    rw [eq]; exact (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp h1.1 cen1.2 (C.le_of_center cen1) (C.isPrincipalSubmodule_span_of_isCenterInBlowup H h1.1 cen1)).pow_mul mM d
  have r := C.hasLogCoordinates_of_le_of_isMonomialSubmodule H h1.1 sI'.1 cen1 cenI' (C.le_of_center cenI') gd mono
  have hModelBoundsIdealAt : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ModelBoundsIdealAt A.F A.unitIdeal A.unitIdeal z := C.modelBoundsIdealAt_self H A.pp h1.1 cen1 gd
  have e := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.pointwiseEquivalent_of_seeEquivalent H A.pp C h1.1 sI'.1 h1.1 hModelBoundsIdealAt r.2.1
  have e2 : A.EquivalentAt s I' z := (hPrincipalizationRelationProps A z hz s I' s hs sI' hs).2.2.2.2.1 R ⟨hR, hcR⟩ ⟨hRI', hcR⟩ (let ⟨C', _⟩ := hsnc; ⟨C'⟩)
  exact ⟨(hPrincipalizationRelationProps A z hz s I' A.unitIdeal hs sI' h1).1 e2.1 e.2, (hPrincipalizationRelationProps A z hz A.unitIdeal I' s h1 sI' hs).1 e.1 e2.2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
