import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableIdealMulPrincipal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem modelOfStableIdealIsFrame_of_existsLocalization (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) (hLE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLocalization vk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfStableIdealIsFrame vk := by
  intro A J hJ
  have hv := hN.var A.F.var hJ.1.1
  obtain ⟨F', c', hX, hloc, pp⟩ := hLE A J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J) hJ ⟨subset_rfl, fun R hR => hV.pt hv.1 hR⟩ ⟨⊤, hV.top hv.1⟩
    (hv.2.2.2 A.F.G A.F.inv hJ.1.2.1)
  exact ⟨F', c', pp, hX, hloc⟩

def MulStableIdealProperties : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame vk) (I Ψ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk A.K), A.IsStableIdeal I → A.IsStableIdeal Ψ → A.IsStableIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I Ψ) ∧
    (∀ w ∈ A.F.normalizedTube, ∀ R, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F I w R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety Ψ) R → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I Ψ) w R) ∧
    (∀ R, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R → (∃ R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I Ψ), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety Ψ) R) ∧
    ∀ w ∈ A.F.normalizedTube, ∀ R R', Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F I w R → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F I w R' → R = R'

theorem mulStableIdealProperties_of_stableUnderIdealOperations (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) (hN2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty vk)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk) (hSO : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations vk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MulStableIdealProperties vk := by
  intro A I Ψ hIs hΨ
  have hX := A.F.var
  have hv := hN.var hX hIs.1.1
  have hopen : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety I) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety I) := ⟨subset_rfl, fun R hR => hV.pt hv.1 hR⟩
  have hΨ' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety I) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety Ψ) := (hI.pull_idl hX hopen hv.2.1.1 hΨ.1.1).1
  have hmul := (hN2.mul hX hIs.1.1 hΨ.1.1).1
  have hv2 := hN.var hv.1 hΨ'
  refine ⟨((hSO A.K A.j A.F A.c).2 _ _ hIs hΨ).2.1, ?_, ?_, ?_⟩
  · intro w _ R hc hp
    refine ⟨?_, hc.2⟩
    rw [hmul]
    exact (hN.of_princ hv.1 hΨ' hc.1).2 hp
  · rintro R hRl ⟨R₀, hR₀, hd⟩
    rw [hmul] at hR₀
    obtain ⟨g, hg⟩ := hv2.2.2.1 R₀ hR₀
    obtain ⟨R₁, hR₁, hd₁⟩ := hv2.2.1.1 R₀ hR₀
    have hR₀l : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R₀ := by
      obtain ⟨A₀, -, hA₀, -⟩ := hV.pt hv2.1 hR₀
      exact (hB.spec_iff.1 hA₀).1
    have e0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety I) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety Ψ) R₀ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety Ψ R₀ := hI.pull_pull hX hv.1 hv.2.1.1 hR₀l ⟨R₁, hR₁, hd₁⟩
    have e1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety I) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety Ψ)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety Ψ) R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety Ψ R :=
      hI.pull_pull hX hv2.1 (fun S hS => by
        obtain ⟨S₁, hS₁, hdS⟩ := hv2.2.1.1 S hS
        obtain ⟨S₀, hS₀, hdS₀⟩ := hv.2.1.1 S₁ hS₁
        exact ⟨S₀, hS₀, hdS₀.1.trans hdS.1, hdS₀.2.trans hdS.2⟩) hRl ⟨R₀, hR₀, hd⟩
    refine ⟨g, ?_⟩
    rw [← e1, hI.pull_at hv2.1 hR₀ hRl hd, ← e0, hg]
    show ((Submodule.span R ((Submodule.span R₀ {g} : Submodule R₀ A.K) : Set A.K) : Submodule R A.K) : Set A.K) = (Submodule.span R {g} : Submodule R A.K)
    congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact Submodule.mem_span_singleton.2 ⟨⟨a, hd.1 a.2⟩, rfl⟩
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.mem_span_singleton_self g))
  · intro w hw R R' hc hc'
    exact (hM.centre (W := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety I) ⟨I, hIs.1, rfl⟩ hw.1).unique hc hc'

def BlowupLocalizationProperties : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame vk) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk A.K) (F' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary vk A.K A.j) (c' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F' F'.X), Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization A.F F' A.c c' J → F'.X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J →
    F'.normalizedTube = A.F.normalizedTube ∧ (∀ (P : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk A.K → Prop), ∀ w ∈ A.F.normalizedTube, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.HasNormalizedTubeNeighborhood F' P w → Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.HasNormalizedTubeNeighborhood A.F P w) ∧
    (∀ R ∈ F'.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates F'.π R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R) ∧
    ∀ I', c'.IsStableIdeal F'.X I' → ∃ I, A.IsStableIdeal I ∧
      (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F'.X I', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F'.X F'.π R = A.boundaryIdeal R ∧ ∃ R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) ∧
      ∀ w ∈ A.F.normalizedTube, (∀ R, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel F' I' w R ↔ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F I w R) ∧ (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.PointwiseEquivalent F' I' (fun R => (R : Set A.K)) w → Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.PointwiseEquivalent A.F I J w)

def StableIdealDescendsFromModel : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame vk) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk A.K) (F' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary vk A.K A.j) (c' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F' F'.X), Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization A.F F' A.c c' J → F'.X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J →
    ∀ I', c'.IsStableIdeal F'.X I' → ∃ I, A.IsStableIdeal I ∧
      ∀ w ∈ A.F.normalizedTube, (∀ R, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel F' I' w R ↔ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F I w R) ∧ (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.PointwiseEquivalent F' I' (fun R => (R : Set A.K)) w → Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.PointwiseEquivalent A.F I J w)

theorem blowupLocalizationProperties_of_stableIdealDescendsFromModel (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk)
    (hTubeTopology : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology vk) (hLF : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizationProperties vk) (hMB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealDescendsFromModel vk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupLocalizationProperties vk := by
  intro A J F' c' hl hX
  obtain ⟨lf1, -, lf3, lf4, -, -, -⟩ := hLF A J F' c' hl
  have mod : A.F.IsAdmissibleBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J) := ⟨J, hl.st.1, rfl⟩
  have htube : A.F.tube (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J) = A.F.tube A.F.X := (hM.var mod).2.2.2.2.1
  have hL : F'.normalizedTube = A.F.normalizedTube := by
    rw [lf3]
    ext w
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [lf1, hX, htube]; exact h.1⟩⟩
  refine ⟨hL, ?_, ?_, ?_⟩
  · rintro P w hwL ⟨N, hNo, hw, hP⟩
    letI tA : TopologicalSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk A.K) := A.F.normTopology
    have h1 : ∀ J' : {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk A.K // Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf F'.X J ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn F'.X J F'.π}, ContinuousOn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm F'.X J'.1) A.F.normalizedTube := by
      intro J'
      have hJ' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J) J'.1 := hX ▸ J'.2.1
      have := hTubeTopology.cont (F := A.F) mod hJ'
      rw [← hX] at this
      exact this
    have h2 : @Continuous A.F.normalizedTube (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk A.K) _ F'.normTopology Subtype.val :=
      continuous_iInf_rng.2 fun J' => continuous_induced_rng.2 (continuousOn_iff_continuous_restrict.1 (h1 J'))
    have h3 : IsOpen (Subtype.val ⁻¹' N : Set A.F.normalizedTube) := @IsOpen.preimage _ _ _ F'.normTopology _ h2 N hNo
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 h3
    refine ⟨U, hU, ?_, ?_⟩
    · have : (⟨w, hwL⟩ : A.F.normalizedTube) ∈ (Subtype.val ⁻¹' U : Set A.F.normalizedTube) := by rw [hUeq]; exact hw
      exact this
    · rintro w' ⟨hw'U, hw'L⟩
      have : (⟨w', hw'L⟩ : A.F.normalizedTube) ∈ (Subtype.val ⁻¹' N : Set A.F.normalizedTube) := by rw [← hUeq]; exact hw'U
      exact hP w' ⟨this, by rw [hL]; exact hw'L⟩
  · intro R hR
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates
    rw [hl.π_eq R hR]
  · intro I' hI'
    obtain ⟨I, hI, hfac⟩ := hMB A J F' c' hl hX I' hI'
    refine ⟨I, hI, fun R hR => ?_, hfac⟩
    have hv := hN.var F'.var hI'.1.1
    obtain ⟨z, hz, hd⟩ := hv.2.1.1 R hR
    have hRl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := by
      obtain ⟨A₀, -, hA₀, -⟩ := hV.pt hv.1 hR
      exact (hB.spec_iff.1 hA₀).1
    exact ⟨(lf4 R hRl ⟨z, hz, hd⟩).1, z, hX ▸ hz, hd⟩

theorem strictSemistableOfStableGoodIdeal_of_mulStableIdealProperties {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hPrincipalizationRelationProps : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties vk) (hLS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsMonomialBlowupOnGoodLocus vk) (hModelOfStableIdealIsFrame : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfStableIdealIsFrame vk) (hFa : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupLocalizationProperties vk) (hMu : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MulStableIdealProperties vk) (hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfStableGoodIdeal vk := by
  intro hStableUnderIdealOps A Z Ψ hZ hΨ
  obtain ⟨I₁, hI₁, _, hls⟩ := hLS A Z Ψ hZ hΨ
  obtain ⟨hs₁, hcn, hpr, huq⟩ := hMu A I₁ Ψ hI₁ hΨ
  obtain ⟨F', c', pp, hX, hloc⟩ := hModelOfStableIdealIsFrame A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) hs₁
  obtain ⟨hL, hNear, hGood, hback⟩ := hFa A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) F' c' hloc hX
  obtain ⟨s, hs, hstar⟩ := hStableUnderIdealOps (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.withFrame A F' c' pp)
  obtain ⟨Z', hZ', hdom, hZf⟩ := hback s hs
  refine ⟨Z', hZ', fun z hz hsee => ?_⟩
  have hc := hPrincipalizationRelationProps A z hz
  have hsee1 : A.BoundsIdealAt Z A.unitIdeal z := (hc Z Z Ψ hZ hZ hΨ).2.1 hsee
  have hEq1 : A.EquivalentAt I₁ Z z := (hls z hz).1 hsee1
  obtain ⟨R₁, hcn₁, hpr₁⟩ := (hls z hz).2 hsee
  obtain ⟨R₂, hcn₂, hg₂⟩ := (hc I₁ I₁ Z hI₁ hI₁ hZ).2.2.1 hEq1.1
  have hR : R₂ = R₁ := huq z hz R₂ R₁ hcn₂ hcn₁
  subst hR
  have hcs : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) z R₂ := hcn z hz R₂ hcn₂ hpr₁
  have hzL' : z ∈ F'.normalizedTube := by rw [hL]; exact hz
  have hmem : R₂ ∈ F'.X := by rw [hX]; exact hcs.1
  obtain ⟨hEqv', hNear'⟩ := hstar z hzL' ⟨R₂, hmem, hcs.2, (hGood R₂ hmem).2 hg₂⟩
  constructor
  · apply hNear _ z hz
    obtain ⟨N, hN, hzN, hP⟩ := hNear'
    refine ⟨N, hN, hzN, fun w' hw' => ?_⟩
    have hw'L : w' ∈ A.F.normalizedTube := by rw [← hL]; exact hw'.2
    have hsee' := hP w' hw'
    have h1' := (hPrincipalizationRelationProps (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.withFrame A F' c' pp) w' hw'.2 s s s hs hs hs).2.2.2.2.2.2.1
    obtain ⟨R, hcnR, hgR⟩ := (hPrincipalizationRelationProps (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.withFrame A F' c' pp) w' hw'.2 s s _ hs hs h1').2.2.1 hsee'
    have hcnA : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F Z' w' R := ((hZf w' hw'L).1 R).1 hcnR
    obtain ⟨hπ, R₀, hR₀, hdomR⟩ := hdom R hcnR.1
    have hgA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R := by
      have : Nonempty (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F'.X F'.π R)) := hgR
      rw [hπ] at this
      exact this
    exact (hPrincipalizationRelationProps A w' hw'L Z' Z' Ψ hZ' hZ' hΨ).2.2.2.1 R hcnA hgA (hpr R (hPt.cen_loc hcnR.2) ⟨R₀, hR₀, hdomR⟩)
  · have e1 : A.EquivalentAt Z' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) z := (hZf z hz).2 hEqv'
    have e2 : A.EquivalentAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) I₁ z := (hc (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) I₁ Z hs₁ hI₁ hZ).2.2.2.2.1 R₂ hcs hcn₂ hg₂
    have a1 : A.BoundsIdealAt Z' I₁ z := (hc Z' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) I₁ hZ' hs₁ hI₁).1 e1.1 e2.1
    have a2 : A.BoundsIdealAt Z' Z z := (hc Z' I₁ Z hZ' hI₁ hZ).1 a1 hEq1.1
    have b1 : A.BoundsIdealAt Z (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) z := (hc Z I₁ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) hZ hI₁ hs₁).1 hEq1.2 e2.2
    have b2 : A.BoundsIdealAt Z Z' z := (hc Z (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I₁ Ψ) Z' hZ hs₁ hZ').1 b1 e1.2
    exact ⟨a2, b2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
