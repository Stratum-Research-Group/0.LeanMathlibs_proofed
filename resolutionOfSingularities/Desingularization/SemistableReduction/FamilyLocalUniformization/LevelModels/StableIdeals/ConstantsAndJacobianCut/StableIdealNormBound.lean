import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MonomialQIdeal
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

theorem exists_unitIdeal_bound_of_stableIdealNormFormula (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (hEx : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModel g) (hStableIdealNormFormula : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g) (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) (hNS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSingleIdealOfTwoBlowupsAtLevel g := by
  intro B a₁ hM hSt hv1 hne
  obtain ⟨La, hLa⟩ := hEx B hne
  obtain ⟨Lb, hLb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallyExistsIdealForm kk g B.K B.variety a₁ B.F.var hSt.1.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.cosupportedInUniformizer g B a₁ hSt.1) hne
  obtain ⟨Lc, hac, hbc⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g B.K).1 La Lb
  refine ⟨Lc, fun L hL 𝔨 h𝔨 h𝔨c hv2 hlm hl1 hl𝔨 hl2 hss => ?_⟩
  obtain ⟨B₀, hB₀⟩ := hLa L (le_trans hac hL)
  obtain ⟨sp, 𝔰, -, h𝔰, -, hdn1, hX0⟩ := hB₀.sp
  have hX : B₀.F.X = sp.𝒳 := hX0.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_model_eq_of_isIdealForm_one h𝔰 hdn1)
  obtain ⟨𝔍, h𝔍, h𝔍c, hdn⟩ := hLb L (le_trans hbc hL) sp
  obtain ⟨s', hs'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupSpreadsOutOfSpaceIsOfLevel kk g B.K L B.variety sp a₁ 𝔍 B.F.var hSt.1.1 h𝔍 hdn hl1
  obtain ⟨𝔍', h𝔍', h𝔍'c, hdn'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealLevelFormExists kk g B.K L _ s' 𝔨 hv1 h𝔨 h𝔨c hl𝔨
  obtain ⟨s'', hs''⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupSpreadsOutOfSpaceIsOfLevel kk g B.K L _ s' 𝔨 𝔍' hv1 h𝔨 h𝔍' hdn' hl2
  have hQ1 : B₀.F.IsAdmissibleIdeal B₀.F.X 𝔍 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAdmissibleIdeal_levelModel_of_isIdealForm p kk g hTS hB₀ hX hSt.1 h𝔍 h𝔍c hdn
  have hs'X : s'.𝒳 = Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍 := by rw [hs', hX]
  have hQ2 : B₀.F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍) 𝔍' :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAdmissibleIdeal_normalizedBlowup_of_isMonomialIdeal p kk g B₀ hQ1 (hs'X ▸ h𝔍') (hs'X ▸ h𝔍'c) (hs'X ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isMonomialIdeal_comap_of_levelMonomials p kk g s' h𝔍' hdn' hlm)
  obtain ⟨𝔗, -, hQ, hnbl, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.blowupComposition kk) L.formField B₀.j B₀.F 𝔍 𝔍' hQ1 hQ2
  have hM₀ : B₀.c.M = [] := by
    have h := hB₀.lifts
    rw [hM] at h
    exact List.forall₂_nil_left_iff.1 h
  have hSt𝔗 : B₀.toTowerFrame.IsStableIdeal 𝔗 := ⟨hQ, fun m hm => by rw [hM₀] at hm; simp at hm⟩
  obtain ⟨a, -, sp', 𝔰', hSta, -, h𝔰', -, hdna, hnbl', -⟩ := hStableIdealNormFormula B L B₀ _ hB₀ 𝔗 hSt𝔗
  have hW : Desingularization.LogRegularModels.normalizedBlowup sp'.𝒳 𝔰' = s''.𝒳 := by rw [← hnbl', hnbl, hs'', hs'X]
  have hred : ∀ S' ∈ Desingularization.LogRegularModels.normalizedBlowup sp'.𝒳 𝔰', ∀ (y : L.formField) (m : ℕ), y ∈ S' → y ^ m ∈ Desingularization.LogRegularModels.spanIn S' {L.formUniformizer} → 0 < m → y ∈ Desingularization.LogRegularModels.spanIn S' {L.formUniformizer} := by
    intro S' hS' y m hy hym hm
    have hS'' : S' ∈ s''.𝒳 := hW ▸ hS'
    by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S'
    · obtain ⟨R, hR, hV, rfl⟩ := s''.vert S' hS'' hv
      obtain ⟨A', hA', hmem, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).pt s''.var hS''
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistable_uniformizer_radical p kk L.formField L.formUniformizer _ ⟨A', hA', hmem⟩ (hss R hR hV).2 y m hy hym hm
    · have hu : Desingularization.LogRegularModels.IsUnitIn S' L.formUniformizer := by
        by_contra hnu
        exact hv ⟨s''.pin S' hS'', hnu⟩
      have : y = (⟨y * (L.formUniformizer)⁻¹, S'.mul_mem hy hu.2.2⟩ : S') • L.formUniformizer := by
        show y = y * (L.formUniformizer)⁻¹ * L.formUniformizer
        rw [mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨s₃, hs₃⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_spreadsOut_of_reducedFiber kk g B.K L B.variety sp' a 𝔰' B.F.var hSta.1.1 h𝔰' hdna hred
  refine ⟨a, hSta.1, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.cosupportedInUniformizer g B a hSta.1, (hNS.var B.F.var hSta.1.1).1, sp.cov,
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealLevelOn_of_levelForm kk g B.K L B.variety sp' a 𝔰' B.F.var hSta.1.1 h𝔰' hdna, s₃.cov, fun R hR hV => ?_⟩
  have hmem : L.comapSubalgebra R ∈ s''.𝒳 := by
    rw [← hW, ← hs₃]
    exact s₃.sub R hR
  obtain ⟨R₂, hR₂, hV₂, e⟩ := s''.vert _ hmem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_nonUnits_of_isVertical L hV)
  have e1 : R = L.baseChangeLocalization (L.comapSubalgebra R) := s₃.lev R hR hV
  have e2 : R₂ = L.baseChangeLocalization (L.comapSubalgebra R₂) := s''.lev R₂ hR₂ hV₂
  rw [e1, e, ← e2]
  exact hR₂

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
