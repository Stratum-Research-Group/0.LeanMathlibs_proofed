import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableSncModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.PullbackStableOverAlgClosed
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableIdealPresentations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealStability
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelFormPresentation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FormEtaleAndValuationExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModelSpacePoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelPointSubalgebra
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SeparatingBlowup
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealWithLevelForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegralClosureIdeal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

theorem forall₂_comp {α β γ : Type*} {r : α → β → Prop} {s : β → γ → Prop} {t : α → γ → Prop}
    (h : ∀ a b c, r a b → s b c → t a c) : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ},
    List.Forall₂ r l₁ l₂ → List.Forall₂ s l₂ l₃ → List.Forall₂ t l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => .cons (h _ _ _ h1 h2) (forall₂_comp h t1 t2)

theorem dominates_trans_of_subalgebra {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {A B C : Subalgebra kk K}
    (h1 : Desingularization.LogRegularModels.Dominates A B) (h2 : Desingularization.LogRegularModels.Dominates B C) : Desingularization.LogRegularModels.Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem localizationIsLevelModel_of_stableIdealNormFormula {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hN : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalizationIsLevelModel g := by
  intro A L B s hB I F' c' pp hπ fx uv hLoc hX'
  have hBs := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  obtain ⟨s', d, sp, 𝔰', hst, hHor, hIdl, hCos, hDn, hnbl, -⟩ := hN A L B s hB I hLoc.st
  obtain ⟨sp0, 𝔰0, -, -, -, -, hX0⟩ := hB.sp
  have ht' : c'.tor = B.c.tor := Desingularization.SemistableReduction.BallFamilies.TorusPresentationLift.eq_of_isTorusPresentation c'.isTor (by rw [hLoc.G_eq]; exact B.c.isTor)
  refine ⟨s', ⟨hB.j_eq, hst, fun l x => ?_, ?_, ⟨sp, 𝔰', hHor, hIdl, hCos, hDn, hX'.trans hnbl⟩, ?_⟩⟩
  · show x ∈ F'.G.pc l ↔ _
    rw [hLoc.G_eq]
    exact hB.gr l x
  · show Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L A.c.tor c'.tor
    rw [ht']
    exact hB.tor
  · refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forall₂_comp (fun m mB m' hP hAt => ?_) hB.lifts hLoc.lifts
    intro S hS R₀ hR₀ hd
    have hSn : S ∈ Desingularization.LogRegularModels.normalizedBlowup B.F.X I := hX' ▸ hS
    obtain ⟨S₀, hS₀, -, -, -, -, -, -, hdS⟩ := hSn
    have hlocS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hBs F'.var hS
    have hS₀' : S₀ ∈ Desingularization.LogRegularModels.normalizedBlowup sp0.𝒳 𝔰0 := hX0 ▸ hS₀
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd2⟩ := hS₀'
    have e2 : R₂ = L.comapSubalgebra R₀ := hV.dom_eq sp0.var hR₂ (sp0.sub R₀ hR₀) hlocS (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_trans_of_subalgebra hdS hd2) hd
    rw [e2] at hd2
    have hAtS : ∀ q, q ∈ mB.presAt S ↔ q ∈ mB.presAt S₀ := by
      intro q
      constructor
      · rintro ⟨i, hi, R₁, hR₁, hd1⟩
        have e : R₁ = S₀ := hV.dom_eq B.F.var ((mB.chart i).2.1 hR₁) hS₀ hlocS hd1 hdS
        exact ⟨i, hi, R₁, hR₁, e ▸ ⟨le_rfl, subset_rfl⟩⟩
      · rintro ⟨i, hi, R₁, hR₁, hd1⟩
        exact ⟨i, hi, R₁, hR₁, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_trans_of_subalgebra hdS hd1⟩
    obtain ⟨h1, h2⟩ := hP S₀ hS₀ R₀ hR₀ hd2
    refine ⟨fun p' hp' => ?_, fun p hp => ?_⟩
    · rw [hAt S hS] at hp'
      exact h1 p' ((hAtS p').1 hp')
    · obtain ⟨p', hp', hdn⟩ := h2 p hp
      exact ⟨p', by rw [hAt S hS]; exact (hAtS p').2 hp', hdn⟩

theorem isCoherentIdeal_uniformizerIdeal {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 L.uniformizerIdeal := by
  intro A _ hAV
  have hpA : L.formUniformizer ∈ A := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).mem_local.2 fun R hR => sp.pin R (hAV hR)
  exact ⟨{L.formUniformizer}, Set.finite_singleton _, Set.singleton_subset_iff.2 hpA, ⟨_, rfl, L.formUniformizer_ne_zero_of_form⟩, fun _ _ => rfl⟩

theorem exists_normalizedBlowup_eq_normalizedBlowup_comp (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] {K : Type u} [Field K] [Algebra kk K] {W : Desingularization.LogRegularModels.Model kk K}
    {𝔰 I π : Desingularization.LogRegularModels.IdealSheaf kk K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (h𝔰 : Desingularization.LogRegularModels.IsCoherentIdeal W 𝔰) (hI : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) I) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal W π)
    (hc𝔰 : Desingularization.LogRegularModels.IsCosupportedIn W 𝔰 π) (hcI : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) I (Desingularization.LogRegularModels.pullback W π)) :
    ∃ d : ℕ, Desingularization.LogRegularModels.IsCoherentIdeal W (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d + 1)) I)) ∧
      Desingularization.LogRegularModels.IsCosupportedIn W (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d + 1)) I)) π ∧
      Desingularization.LogRegularModels.normalizedBlowup W (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d + 1)) I)) = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) I ∧
      ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup W 𝔰, Desingularization.LogRegularModels.pullback W (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d + 1)) I)) R = Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d + 1)) I R := by
  obtain ⟨d₀, h⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupComp kk hW h𝔰 hI
  obtain ⟨hp, hn⟩ := h (d₀ + 1) (Nat.le_succ d₀)
  have hNv := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hW h𝔰
  have hId := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hVv := hNv.1
  have hop : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.isOpenIn_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) hVv
  have hPl := hId.pull_idl hW hop hNv.2.1.1 h𝔰
  have hPd : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d₀ + 1)) := (hId.ops hPl.1 hPl.1).2.2.1 (d₀ + 1)
  have hJ : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d₀ + 1)) I) := (hId.ops hPd hI).1
  have hcg := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.closureExtensionProperties kk hW hVv hJ
  have hc1 : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.LogRegularModels.pullback W 𝔰) (Desingularization.LogRegularModels.pullback W π) := hPl.2.1 π hc𝔰
  have hc2 : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d₀ + 1)) (Desingularization.LogRegularModels.pullback W π) := (hId.ops_cos hop hPl.1 hPl.1 hc1).2.2.2.1 (d₀ + 1)
  have hc3 : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup W 𝔰) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback W 𝔰) (d₀ + 1)) I) (Desingularization.LogRegularModels.pullback W π) := (hId.ops_cos hop hPd hI hc2).1 hcI
  exact ⟨d₀, hcg.1, hcg.2.2.1 π hπ hc3, hn, hp⟩

theorem preservesCoeffs_pullback_of_levelModel {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE}
    {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s) {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety}
    {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔰 : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰) (hDn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s 𝔰) (hX : B.F.X = Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰) :
    ∀ S ∈ B.F.X, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs B.c.tor.τ (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰 S) := by
  have hBs := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hK := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.coeffPreservationProperties kk
  have hT : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations kk := Desingularization.SemistableReduction.BallFamilies.hasTorusPresentations kk hBs (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk) (Desingularization.SemistableReduction.BallFamilies.FamilyAxioms.coeffSpanProperties kk)
  intro S hS
  have hkS : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs B.c.tor.τ (S : Set L.formField) := hT.keeps_sp B.c.isTor B.F.inv S hS
  have hlocS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hBs B.F.var hS
  have hS' : S ∈ Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰 := hX ▸ hS
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hS'
  rw [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).pull_at sp.var hR₁ hlocS hd]
  by_cases hu : Desingularization.LogRegularModels.IsUnitIn R₁ L.formUniformizer
  · have h1 : (1 : L.formField) ∈ 𝔰 R₁ := hDn.2 R₁ hR₁ hu
    refine hK.kspan _ hkS (fun f hf e => ?_)
    have hfS : f ∈ S := hd.1 (((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.isOpenIn_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) sp.var)
      h𝔰 hR₁).1 hf)
    have hc : coeff e (B.c.tor.τ f) ∈ S := hkS f hfS e
    have hm := Submodule.smul_mem (Submodule.span S (𝔰 R₁)) (⟨_, hc⟩ : S) (Submodule.subset_span h1)
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at hm
    exact hm
  · obtain ⟨R, hR, hv, rfl⟩ := sp.vert R₁ hR₁ ⟨sp.pin R₁ hR₁, hu⟩
    have hIL := (hDn.1 R hR).1
    have htk := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties.torusPresentation_mapsCoeffsInto hTS A hB.st R hR
    have hEq : A.c.tor.PreservesSubalgebra R := fun f hf => hTS.keeps_sp A.c.isTor A.F.inv R hR f hf
    have hk := (Desingularization.SemistableReduction.LevelSubrings.ideal_stable_iff_form_stable kk g A.K L A.c.tor B.c.tor R (s R) hB.tor (Or.inr ⟨hv, sp.lev R hR hv⟩) hEq hIL).1 htk
    rw [(hDn.1 R hR).2]
    exact hK.kspan _ hkS (fun f hf e => Submodule.subset_span (hk f hf e))

theorem preservesCoeffs_mulIdeal_powIdeal_pullback_of_levelModel {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE}
    {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s) {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety}
    {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔰 : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰) (hDn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s 𝔰) (hX : B.F.X = Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰) {I : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (hI : B.toTowerFrame.IsStableIdeal I) (d : ℕ) : ∀ S ∈ B.F.X, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs B.c.tor.τ (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) d) I S) := by
  have hK := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.coeffPreservationProperties kk
  have hT : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations kk := Desingularization.SemistableReduction.BallFamilies.hasTorusPresentations kk (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk)
    (Desingularization.SemistableReduction.BallFamilies.FamilyAxioms.coeffSpanProperties kk)
  intro S hS
  have hkS : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs B.c.tor.τ (S : Set L.formField) := hT.keeps_sp B.c.isTor B.F.inv S hS
  have hIk := (hT.invIdl_iff B.c.isTor B.F.inv hI.1.1).1 hI.1.2.1 S hS
  exact Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_spanIn_mul hK _ hkS
    (Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_span_pow hK _ hkS (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.preservesCoeffs_pullback_of_levelModel hTS hB h𝔰 hDn hX S hS) d) hIk

theorem keeps_of_isIdealForm_extendByClosure {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) (hCoeffPreservationProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE)
    {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s)
    {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety} {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔰 : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰) (hDn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s 𝔰) (hX : B.F.X = Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰)
    {I : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (hI : B.toTowerFrame.IsStableIdeal I) (d : ℕ) (s' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K)
    (hDn' : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s' (Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) d) I)))
    (hs' : ∀ R ∈ A.variety, s' R = L.spanImage R (Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) d) I) (L.comapSubalgebra R))) :
    ∀ R ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto A.c.tor.τ (s' R) := by
  intro R hR
  have hkR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto A.c.tor.τ (R : Set A.K) := hTS.keeps_sp A.c.isTor A.F.inv R hR
  by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · have hEq : A.c.tor.PreservesSubalgebra R := fun f hf => hkR f hf
    have hlev : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L R ∨ (Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) := Or.inr ⟨hv, sp.lev R hR hv⟩
    have teq := (Desingularization.SemistableReduction.LevelSubrings.presentationEquivIffLevelForm kk g A.K L A.c.tor B.c.tor R hB.tor hlev).1 hEq
    refine (Desingularization.SemistableReduction.LevelSubrings.ideal_stable_iff_form_stable kk g A.K L A.c.tor B.c.tor R (s' R) hB.tor hlev hEq (hDn'.1 R hR).1).2 ?_
    rw [← (hDn'.1 R hR).2]
    rintro f ⟨hfR, hfS⟩ e
    exact ⟨teq f hfR e, fun S hS hle => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.preservesCoeffs_mulIdeal_powIdeal_pullback_of_levelModel hTS hB h𝔰 hDn hX hI d S hS f (hfS S hS hle) e⟩
  · have hu := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_isUnitIn_of_not_isVertical L hv
    have h1 := hDn'.2 (L.comapSubalgebra R) (sp.sub R hR) hu
    rw [hs' R hR]
    refine hCoeffPreservationProperties.kspan _ hkR (fun f hf e => ?_)
    obtain ⟨y, hy, rfl⟩ := hf
    have hc : coeff e (A.c.tor.τ (L.incl y)) ∈ R := hkR _ hy.1 e
    have hm := Submodule.smul_mem (Submodule.span R (L.incl '' Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) d) I) (L.comapSubalgebra R)))
      (⟨_, hc⟩ : R) (Submodule.subset_span ⟨1, h1, map_one L.incl⟩)
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at hm
    exact hm

theorem exists_embedding_coeff_eq_of_isLevelFormPresentation {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
    {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') (y : L.formField) (e : Fin p.N →₀ ℕ) :
    ∃ d, L.incl (coeff d (p'.τ y)) = coeff e (p.τ (L.incl y)) := by
  obtain ⟨hN, -, -, hc⟩ := h
  refine ⟨Finsupp.equivMapDomain (finCongr hN).symm e, ?_⟩
  rw [hc, ← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl]

theorem coeffIn_integralClosure_pow_mul_of_levelModel {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hIcl : Desingularization.SemistableReduction.LevelSubrings.IntegralClosureIdealCommutesForm.{u}) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE}
    {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s) {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety}
    {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔰 : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰) (hDn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s 𝔰) {I : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (hI : B.toTowerFrame.IsStableIdeal I) (d : ℕ)
    {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.variety} (hm : m ∈ A.c.M) {mB : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily B.F.X} (hmB : mB ∈ B.c.M)
    {R : Subalgebra g.vE.integer A.K} (hR : R ∈ A.variety) (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K} (hp : p ∈ m.presentationsAt R)
    {S : Subalgebra kk L.formField} (hS : S ∈ B.F.X) (hd : Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R)) {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField}
    (hp' : p' ∈ mB.presAt S) (hdn : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') :
    ∀ x ∈ Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I S, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal S (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I S)) (p'.τ x) := by
  have hBs := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hIc := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms kk
  have hlocS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hBs B.F.var hS
  have hk : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p'.τ (S : Set L.formField) :=
    Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties.preservesCoeffs_of_mem_presAt hBs (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.coeffPreservationProperties kk) B.F.var mB hS hp'
  have hpa : Desingularization.LogRegularModels.pullback sp.𝒳 𝔰 S = Desingularization.LogRegularModels.spanIn S (𝔰 (L.comapSubalgebra R)) :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).pull_at sp.var (sp.sub R hR) hlocS hd
  have hsR : s R = L.spanImage R (𝔰 (L.comapSubalgebra R)) := by rw [(hDn.1 R hR).2]; exact (hDn.1 R hR).1
  have g1 : Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.MapsToIntegralClosureCoeffs p'.τ S (Submodule.span S (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰 S)) := by
    apply Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.mapsToIntegralClosureCoeffs_span hIc _ hk
    intro x hx
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal S (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰 S) = Desingularization.LogRegularModels.integralClosureIdeal S (𝔰 (L.comapSubalgebra R)) := by rw [hpa]; exact (hIc.span (R := S)).2.1
    rw [e1, ← (hIc.span (R := S)).1]
    rw [hpa] at hx
    refine Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.hasCoeffsIn_spanIn_of_mem_spanIn _ hk (fun f hf => ?_) x hx
    rw [(hIc.span (R := S)).1]
    intro e'
    obtain ⟨e, he⟩ : ∃ e, Finsupp.equivMapDomain (finCongr hdn.1) e' = e := ⟨_, rfl⟩
    have hc := hdn.2.2.2 f e'
    rw [he] at hc
    have hfs : L.incl f ∈ s R := by rw [(hDn.1 R hR).2] at hf; exact hf
    have h1 := hB.st.2 m hm R hR p hp (L.incl f) hfs e
    rw [← hc, hsR] at h1
    have h2 : coeff e' (p'.τ f) ∈ Desingularization.LogRegularModels.integralClosureIdeal (L.comapSubalgebra R) (𝔰 (L.comapSubalgebra R)) := by
      rw [← hIcl kk g A.K L R hv (sp.lev R hR hv) (𝔰 (L.comapSubalgebra R))
        ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.isOpenIn_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) sp.var) h𝔰 (sp.sub R hR)).1]
      exact h1
    exact hIc.mono hd.1 (fun y hy => (hIc.span (R := S)).2.2.1 (Submodule.subset_span hy)) h2
  have g2 : Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.MapsToIntegralClosureCoeffs p'.τ S (Submodule.span S (I S)) :=
    Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.mapsToIntegralClosureCoeffs_span hIc _ hk (fun x hx => hI.2 mB hmB S hS p' hp' x hx)
  have g3 := Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.mapsToIntegralClosureCoeffs_mul hIc _ hk (Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.mapsToIntegralClosureCoeffs_pow_succ hIc _ hk g1 d) g2
  intro x hx
  rw [Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.mulIdeal_powIdeal_eq_span_pow_mul] at hx ⊢
  exact g3 x hx

theorem families_stable_of_levelModel {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hIcl : Desingularization.SemistableReduction.LevelSubrings.IntegralClosureIdealCommutesForm.{u}) (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE)
    (hVS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hCoeffPreservationProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hIcS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties g.vE)
    {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s)
    {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety} {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔰 : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰) (hDn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s 𝔰) (hX : B.F.X = Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰)
    {I : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (hI : B.toTowerFrame.IsStableIdeal I) (d : ℕ)
    (hpull : ∀ S ∈ B.F.X, Desingularization.LogRegularModels.pullback sp.𝒳 (Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I)) S =
      Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I S) (s' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K)
    (hDn' : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s' (Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I)))
    (hs' : ∀ R ∈ A.variety, s' R = L.spanImage R (Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I) (L.comapSubalgebra R))) :
    ∀ m ∈ A.c.M, m.StabilizesIdeal A.variety s' := by
  have hBs := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hIc := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms kk
  have hNv := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var sp.var h𝔰
  have hlocV : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := fun R' h => Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hBs hNv.1 h
  intro m hm R hR p hp f hf e
  obtain ⟨mB, hmB, hP⟩ := Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup.exists_mem_of_forall₂_of_mem hB.lifts m hm
  have hkR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ (R : Set A.K) := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties.mapsCoeffsInto_of_mem_presentationsAt hBS hVS hCoeffPreservationProperties A.F.var m hR hp
  rw [hs' R hR] at hf ⊢
  set T := Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I) (L.comapSubalgebra R) with hT
  have eI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (L.spanImage R T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (L.incl '' T) := (hIcS.span (R := R)).2.1
  by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · rw [eI, ← (hIcS.span (R := R)).1]
    refine hCoeffPreservationProperties.kspan _ hkR (fun x hx => ?_) f hf e
    rw [(hIcS.span (R := R)).1]
    obtain ⟨y, hy, rfl⟩ := hx
    intro e'
    obtain ⟨S₀, hS₀, hd₀⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties kk).surj sp.var hNv.2.1 hlocV (sp.sub R hR)
    obtain ⟨p₀, -, hdn₀⟩ := (hP S₀ (hX ▸ hS₀) R hR hd₀).2 p hp
    obtain ⟨d₀, hc₀⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_embedding_coeff_eq_of_isLevelFormPresentation hdn₀ y e'
    rw [← hc₀, ← eI]
    have hT' : T ⊆ (L.comapSubalgebra R : Set L.formField) := fun z hz => hz.1
    have hmem : coeff d₀ (p₀.τ y) ∈ Desingularization.LogRegularModels.integralClosureIdeal (L.comapSubalgebra R) T := by
      refine ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties kk).icl_test sp.var hNv.2.1 hlocV (sp.sub R hR)).2 (fun S hS hdS => ?_)
      obtain ⟨pS, hpS, hdnS⟩ := (hP S (hX ▸ hS) R hR hdS).2 p hp
      obtain ⟨dS, hcS⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_embedding_coeff_eq_of_isLevelFormPresentation hdnS y e'
      have eS : coeff dS (pS.τ y) = coeff d₀ (p₀.τ y) := L.incl.injective (hcS.trans hc₀.symm)
      rw [← eS]
      have hyJ := hy.2 S (hX ▸ hS) hdS.1
      have hg := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coeffIn_integralClosure_pow_mul_of_levelModel hIcl hB h𝔰 hDn hI d hm hmB hR hv hp (hX ▸ hS) hdS hpS hdnS y hyJ dS
      have eJ : Desingularization.LogRegularModels.integralClosureIdeal S (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I S) = Desingularization.LogRegularModels.integralClosureIdeal S T := by
        rw [← hpull S (hX ▸ hS), (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).pull_at sp.var (sp.sub R hR) (hlocV S hS) hdS]
        exact (hIc.span (R := S)).2.1
      rw [← eJ]
      exact hg
    rw [← hIcl kk g A.K L R hv (sp.lev R hR hv) T hT'] at hmem
    exact hmem
  · have hu := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_isUnitIn_of_not_isVertical L hv
    have h1 : (1 : L.formField) ∈ T := hDn'.2 (L.comapSubalgebra R) (sp.sub R hR) hu
    rw [← (hIcS.span (R := R)).1]
    refine hCoeffPreservationProperties.kspan _ hkR (fun x hx => ?_) f hf e
    obtain ⟨y, hy, rfl⟩ := hx
    intro e'
    have hc : coeff e' (p.τ (L.incl y)) ∈ R := hkR _ hy.1 e'
    have h1' : (1 : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (L.spanImage R T) :=
      (hIcS.span (R := R)).2.2.1 (Submodule.subset_span (Submodule.subset_span ⟨1, h1, map_one _⟩))
    have hm := Submodule.smul_mem (Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (L.spanImage R T))) (⟨_, hc⟩ : R) (Submodule.subset_span h1')
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at hm
    exact hm

theorem pullback_boundaryIdeal_subset_span_uniformizer {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {R : Subalgebra g.vE.integer A.K} :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety A.F.π R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb A.K g.π} := by
  have hϖ : algebraMap g.Eb A.K A.F.ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb A.K g.π} := by
    have hv : g.vE (A.F.ϖ / g.π) ≤ 1 := by
      have h1 : g.vE A.F.ϖ = g.vE g.π := by
        apply NNReal.coe_injective
        rw [A.F.nrm, g.nrm]
      rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 g.π_ne)]
    have e : algebraMap g.Eb A.K A.F.ϖ = algebraMap g.Eb A.K (A.F.ϖ / g.π) * algebraMap g.Eb A.K g.π := by
      rw [← map_mul, div_mul_cancel₀ _ g.π_ne]
    rw [e]
    have hm := Submodule.smul_mem (Submodule.span R {algebraMap g.Eb A.K g.π}) (⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ hv⟩ : R)
      (Submodule.subset_span rfl)
    rw [Subalgebra.smul_def, smul_eq_mul] at hm
    exact hm
  apply Submodule.span_le.2
  rintro f ⟨R₀, hR₀, hd, hf⟩
  rw [A.F.const R₀ hR₀] at hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  have hm := Submodule.smul_mem (Submodule.span R {algebraMap g.Eb A.K g.π}) (⟨_, hd.1 r.2⟩ : R) hϖ
  rw [Subalgebra.smul_def, smul_eq_mul] at hm
  rw [Subalgebra.smul_def, smul_eq_mul]
  exact hm

theorem isStableIdeal_of_families_stable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE)
    {s' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hIdl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety s') (hcos : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn A.variety s' (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g A.K))
    (htor : ∀ R ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto A.c.tor.τ (s' R)) (hmem : ∀ m ∈ A.c.M, m.StabilizesIdeal A.variety s') : A.IsStableIdeal s' :=
  ⟨⟨hIdl, (hTS.invIdl_iff A.c.isTor A.F.inv hIdl).2 htor, fun R hR _ hx => hcos R hR (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pullback_boundaryIdeal_subset_span_uniformizer A hx)⟩, hmem⟩

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def IsAttainedMaxAbsValue (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K) (X : Set L.formField) (a : ℝ) : Prop :=
  (∀ f ∈ X, z.v (L.incl f) ≤ a) ∧ ∃ f ∈ X, z.v (L.incl f) = a

theorem isAttainedMaxAbsValue_unique {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {X : Set L.formField} {a b : ℝ} (ha : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z X a)
    (hb : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z X b) : a = b := by
  obtain ⟨f, hf, rfl⟩ := ha.2
  obtain ⟨f', hf', rfl⟩ := hb.2
  exact le_antisymm (hb.1 f hf) (ha.1 f' hf')

theorem isAttainedMaxAbsValue_spanIn {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {S : Subalgebra kk L.formField}
    (hS : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) {X : Set L.formField} (hX : X ⊆ S) {a : ℝ} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z X a) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z (Desingularization.LogRegularModels.spanIn S X) a := by
  refine ⟨fun f hf => ?_, h.2.imp fun f hf => ⟨Submodule.subset_span hf.1, hf.2⟩⟩
  have ha0 : 0 ≤ a := by obtain ⟨f, -, rfl⟩ := h.2; exact z.nonneg _
  have hspan : ∀ x ∈ Submodule.span S X, x ∈ S ∧ z.v (L.incl x) ≤ a := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hX hx, h.1 x hx⟩
    | zero => exact ⟨Subalgebra.zero_mem _, by
        rw [map_zero, (z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]; exact ha0⟩
    | add x y _ _ hx hy =>
      refine ⟨Subalgebra.add_mem _ hx.1 hy.1, ?_⟩
      rw [map_add]
      exact le_trans (z.add _ (hS x hx.1).1 _ (hS y hy.1).1) (max_le hx.2 hy.2)
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨Subalgebra.mul_mem _ c.2 hx.1, ?_⟩
      rw [map_mul, z.mul _ (hS c c.2).1 _ (hS x hx.1).1]
      calc z.v (L.incl c) * z.v (L.incl x) ≤ 1 * a := mul_le_mul (hS c c.2).2 hx.2 (z.nonneg _) zero_le_one
        _ = a := one_mul _
  exact (hspan f hf).2

theorem isAttainedMaxAbsValue_mul {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {S : Subalgebra kk L.formField}
    (hS : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) {X Y : Set L.formField} (hX : X ⊆ S) (hY : Y ⊆ S) {a b : ℝ}
    (ha : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z X a) (hb : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z Y b) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z {f | ∃ x ∈ X, ∃ y ∈ Y, f = x * y} (a * b) := by
  have hb0 : 0 ≤ b := by obtain ⟨f, -, rfl⟩ := hb.2; exact z.nonneg _
  refine ⟨?_, ?_⟩
  · rintro f ⟨x, hx, y, hy, rfl⟩
    rw [map_mul, z.mul _ (hS x (hX hx)).1 _ (hS y (hY hy)).1]
    exact mul_le_mul (ha.1 x hx) (hb.1 y hy) (z.nonneg _) (le_trans (z.nonneg _) (ha.1 x hx))
  · obtain ⟨x, hx, hxa⟩ := ha.2
    obtain ⟨y, hy, hyb⟩ := hb.2
    refine ⟨x * y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [map_mul, z.mul _ (hS x (hX hx)).1 _ (hS y (hY hy)).1, hxa, hyb]

theorem isAttainedMaxAbsValue_span_pow {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {S : Subalgebra kk L.formField}
    (hS : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) {X : Set L.formField} (hX : X ⊆ S) {a : ℝ} (ha : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z X a) :
    ∀ n : ℕ, (((Submodule.span S X) ^ n : Submodule S L.formField) : Set L.formField) ⊆ S ∧
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z (((Submodule.span S X) ^ n : Submodule S L.formField) : Set L.formField) (a ^ n)
  | 0 => by
    rw [pow_zero, pow_zero]
    refine ⟨fun f hf => ?_, fun f hf => ?_, ⟨1, Submodule.mem_one.2 ⟨1, map_one _⟩, by rw [map_one, z.one]⟩⟩
    · obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf; exact y.2
    · obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf; exact (hS y y.2).2
  | n + 1 => by
    obtain ⟨h1, h2⟩ := isAttainedMaxAbsValue_span_pow hS hX ha n
    rw [Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties.coe_span_pow_succ_eq_spanIn_mul, pow_succ]
    have hm := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_mul hS h1 hX h2 ha
    have hsub : {f | ∃ x ∈ (((Submodule.span S X) ^ n : Submodule S L.formField) : Set L.formField), ∃ y ∈ X, f = x * y} ⊆ S := by
      rintro f ⟨x, hx, y, hy, rfl⟩; exact S.mul_mem (h1 hx) (hX hy)
    exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_subset hsub, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_spanIn hS hsub hm⟩
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem toFun_le_of_mem_spanImage_of_isAttainedMaxAbsValue {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {R : Subalgebra g.vE.integer K} (hc : z.HasCenter R)
    {T : Set L.formField} (hT : ∀ y ∈ T, L.incl y ∈ R) {a : ℝ} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z T a) : ∀ f ∈ L.spanImage R T, z.v f ≤ a := by
  have ha0 : 0 ≤ a := by obtain ⟨f, -, rfl⟩ := h.2; exact z.nonneg _
  have hspan : ∀ x ∈ Submodule.span R (L.incl '' T), x ∈ R ∧ z.v x ≤ a := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact ⟨hT y hy, h.1 y hy⟩
    | zero => exact ⟨Subalgebra.zero_mem _, by
        rw [(z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]; exact ha0⟩
    | add x y _ _ hx hy =>
      exact ⟨Subalgebra.add_mem _ hx.1 hy.1, le_trans (z.add _ (hc.1 hx.1) _ (hc.1 hy.1)) (max_le hx.2 hy.2)⟩
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨Subalgebra.mul_mem _ c.2 hx.1, ?_⟩
      rw [z.mul _ (hc.1 c.2) _ (hc.1 hx.1)]
      calc z.v c * z.v x ≤ 1 * a := mul_le_mul (hc.2 c c.2).1 hx.2 (z.nonneg _) zero_le_one
        _ = a := one_mul _
  exact fun f hf => (hspan f hf).2

theorem idealNorm_eq_of_isAttainedMaxAbsValue {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K}
    {R : Subalgebra g.vE.integer K} (hR : R ∈ X) (hc : z.HasCenter R) (hu : ∀ R' ∈ X, z.HasCenter R' → R' = R)
    {T : Set L.formField} (hT : ∀ y ∈ T, L.incl y ∈ R) (hJ : J R = L.spanImage R T) {a : ℝ} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z T a) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm X J z = a := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨y, hy, hya⟩ := h.2
    exact ⟨R, hR, hc, L.incl y, by rw [hJ]; exact Submodule.subset_span ⟨y, hy, rfl⟩, hya.symm⟩
  · rintro _ ⟨R', hR', hc', f, hf, rfl⟩
    obtain rfl := hu R' hR' hc'
    rw [hJ] at hf
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toFun_le_of_mem_spanImage_of_isAttainedMaxAbsValue hc hT h f hf

theorem isLevelCenter_comapSubalgebra_of_hasCenter {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {R : Subalgebra g.vE.integer K} (hc : z.HasCenter R) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z (L.comapSubalgebra R) := by
  refine ⟨fun x hx => hc.1 hx, fun f hf => ⟨(hc.2 _ hf).1, ?_⟩⟩
  rw [(hc.2 _ hf).2]
  have hinj := L.incl.injective
  constructor
  · intro h hu
    exact h ⟨hf, fun h0 => hu.2.1 (hinj (by rw [h0, map_zero])), by rw [← map_inv₀]; exact hu.2.2⟩
  · intro h hu
    exact h ⟨hu.1, fun h0 => hu.2.1 (by rw [h0, map_zero]), by show L.incl f⁻¹ ∈ R; rw [map_inv₀]; exact hu.2.2⟩

theorem isLevelCenter_of_dominates {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {S R₁ : Subalgebra kk L.formField} (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S)
    (hd : Desingularization.LogRegularModels.Dominates S R₁) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z R₁ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hu
    exact ((hc.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu
    exact (hc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnu⟩).2

theorem isLocalSubalgebra_levelPointSubalgebra {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z) := by
  intro x hx
  have hx' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 hx
  rcases lt_or_eq_of_le hx'.2 with hlt | heq
  · right
    have h1x : (1 - x) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hx
    have h1x' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 h1x
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_levelPointSubalgebra_of_eq_one h1x (le_antisymm h1x'.2 ?_)
    have ha := z.add _ h1x'.1 _ hx'.1
    rw [← map_add, sub_add_cancel, map_one, z.one] at ha
    rcases le_max_iff.1 ha with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  · exact Or.inl (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_levelPointSubalgebra_of_eq_one hx heq)

theorem dominates_levelPointSubalgebra_of_isLevelCenter {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {T : Subalgebra kk L.formField} (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z T) :
    Desingularization.LogRegularModels.Dominates (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z) T := by
  refine ⟨fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.2 ⟨hT.1 hx, (hT.2 x hx).1⟩,
    fun f hf => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.2 ⟨hT.1 hf.1, (hT.2 f hf.1).1⟩, fun hu => ?_⟩⟩
  have hlt := (hT.2 f hf.1).2.2 hf.2
  have hi := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 hu.2.2
  have hm := z.mul _ (hT.1 hf.1) _ hi.1
  rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one, z.one] at hm
  have hlt' : z.v (L.incl f) * z.v (L.incl f⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi.2 (z.nonneg _)) (by rw [mul_one]; exact hlt)
  exact absurd hm.symm hlt'.ne

theorem exists_isAttainedMaxAbsValue_of_isCoherentIdeal [Desingularization.PerfectBaseField kk] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {W : Desingularization.LogRegularModels.Model kk L.formField} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal W 𝔍) {R₀ : Subalgebra kk L.formField} (hR₀ : R₀ ∈ W)
    (hS : ∀ x ∈ R₀, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) : ∃ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z (𝔍 R₀) a := by
  obtain ⟨hsub, -, T, hTf, ⟨f₀, hf₀, -⟩, hT⟩ :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.isOpenIn_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) hW) h𝔍 hR₀
  have hTJ : T ⊆ 𝔍 R₀ := by rw [hT]; exact Submodule.subset_span
  obtain ⟨f₁, hf₁, hmax⟩ := Set.exists_max_image T (fun f => z.v (L.incl f)) hTf ⟨f₀, hf₀⟩
  refine ⟨z.v (L.incl f₁), ?_⟩
  rw [hT]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_spanIn hS (fun x hx => hsub (hTJ hx)) ⟨hmax, f₁, hf₁, rfl⟩
end

theorem existsUnique_hasCenter_of_isLevelCenter {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE}
    {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety} {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (hX : B.F.X = Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰)
    {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE A.K} (hz : z ∈ A.F.normalizedTube) {S : Subalgebra kk L.formField} (hS : S ∈ B.F.X) (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S) :
    ∃ R ∈ A.variety, z.HasCenter R ∧ Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R) ∧ ∀ R' ∈ A.variety, z.HasCenter R' → R' = R := by
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hpS := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerOnLevelVertical kk g A L B z hz S hS hc
  obtain ⟨⟨-, -, R, hR, hcR⟩, -⟩ := hz
  have hS' : S ∈ Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰 := hX ▸ hS
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hS'
  have e₁ : R₁ = L.comapSubalgebra R :=
    hV.dom_eq sp.var hR₁ (sp.sub R hR) Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalSubalgebra_levelPointSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_levelPointSubalgebra_of_isLevelCenter (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLevelCenter_of_dominates hc hd)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_levelPointSubalgebra_of_isLevelCenter (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLevelCenter_comapSubalgebra_of_hasCenter hcR))
  subst e₁
  have hpR : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_comapSubalgebra L R, fun hu => hpS.2 ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩⟩
  refine ⟨R, hR, hcR, hd, fun R' hR' hc' => ?_⟩
  have e : L.comapSubalgebra R' = L.comapSubalgebra R :=
    hV.dom_eq sp.var (sp.sub R' hR') (sp.sub R hR) Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalSubalgebra_levelPointSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_levelPointSubalgebra_of_isLevelCenter (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLevelCenter_comapSubalgebra_of_hasCenter hc')) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_levelPointSubalgebra_of_isLevelCenter (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLevelCenter_comapSubalgebra_of_hasCenter hcR))
  have hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isVertical_of_formUniformizer_mem_nonUnits L hpR
  have hv' : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isVertical_of_formUniformizer_mem_nonUnits L (e ▸ hpR)
  calc R' = L.baseChangeLocalization (L.comapSubalgebra R') := sp.lev R' hR' hv'
    _ = L.baseChangeLocalization (L.comapSubalgebra R) := by rw [e]
    _ = R := (sp.lev R hR hv).symm

theorem idealNorm_eq_mul_pow_of_isLevelCenter {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE}
    {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety}
    {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔰 : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰) (hDn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s 𝔰) (hX : B.F.X = Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰) {I : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (hI : B.toTowerFrame.IsStableIdeal I) (d : ℕ) (h𝔰' : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 (Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I)))
    (hpull : ∀ S ∈ B.F.X, Desingularization.LogRegularModels.pullback sp.𝒳 (Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I)) S =
      Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I S) (s' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K)
    (hs' : ∀ R ∈ A.variety, s' R = L.spanImage R (Desingularization.LogRegularModels.extendByClosure B.F.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I) (L.comapSubalgebra R))) :
    ∀ z ∈ A.F.normalizedTube, ∀ S ∈ B.F.X, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S → ∀ t : ℝ, (∀ f ∈ I S, z.v (L.incl f) ≤ t) →
      (∃ f ∈ I S, z.v (L.incl f) = t) → A.idealNorm s' z = t * A.idealNorm s z ^ (d + 1) := by
  intro z hz S hS hc t ht1 ht2
  have hId := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hop := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.isOpenIn_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) sp.var
  obtain ⟨R, hR, hcR, hd, hu⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsUnique_hasCenter_of_isLevelCenter hX hz hS hc
  have hS1 : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1 := fun x hx => ⟨hc.1 hx, (hc.2 x hx).1⟩
  have hcs := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLevelCenter_comapSubalgebra_of_hasCenter (L := L) hcR
  have hR1 : ∀ x ∈ L.comapSubalgebra R, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1 := fun x hx => ⟨hcs.1 hx, (hcs.2 x hx).1⟩
  obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isAttainedMaxAbsValue_of_isCoherentIdeal sp.var h𝔰 (sp.sub R hR) hR1
  obtain ⟨a', ha'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isAttainedMaxAbsValue_of_isCoherentIdeal sp.var h𝔰' (sp.sub R hR) hR1
  have hlocS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) B.F.var hS
  have hsubR : ∀ {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}, Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔍 → 𝔍 (L.comapSubalgebra R) ⊆ S := fun h x hx =>
    hd.1 ((hId.at_pt hop h (sp.sub R hR)).1 hx)
  have hPS : Desingularization.LogRegularModels.pullback sp.𝒳 𝔰 S = Desingularization.LogRegularModels.spanIn S (𝔰 (L.comapSubalgebra R)) := hId.pull_at sp.var (sp.sub R hR) hlocS hd
  have hPmax : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰 S) a := by rw [hPS]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_spanIn hS1 (hsubR h𝔰) ha
  have hPsub : Desingularization.LogRegularModels.pullback sp.𝒳 𝔰 S ⊆ S := by rw [hPS]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_subset (hsubR h𝔰)
  have hIsub : I S ⊆ S := (hId.at_pt (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.isOpenIn_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) B.F.var) hI.1.1 hS).1
  obtain ⟨hpowsub, hpow⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_span_pow hS1 hPsub hPmax (d + 1)
  have hprod := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_mul hS1 hpowsub hIsub hpow ⟨ht1, ht2⟩
  have hprodsub : {f | ∃ x ∈ (((Submodule.span S (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰 S)) ^ (d + 1) : Submodule S L.formField) : Set L.formField),
      ∃ y ∈ I S, f = x * y} ⊆ S := by
    rintro f ⟨x, hx, y, hy, rfl⟩; exact S.mul_mem (hpowsub hx) (hIsub hy)
  have hJ1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I S) (a ^ (d + 1) * t) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_spanIn hS1 hprodsub hprod
  have hJ2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsAttainedMaxAbsValue L z (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.LogRegularModels.pullback sp.𝒳 𝔰) (d + 1)) I S) a' := by
    rw [← hpull S hS, hId.pull_at sp.var (sp.sub R hR) hlocS hd]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_spanIn hS1 (hsubR h𝔰') ha'
  have e : a' = a ^ (d + 1) * t := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAttainedMaxAbsValue_unique hJ2 hJ1
  have hsR : s R = L.spanImage R (𝔰 (L.comapSubalgebra R)) := by rw [(hDn.1 R hR).2]; exact (hDn.1 R hR).1
  have hn1 : A.idealNorm s z = a := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealNorm_eq_of_isAttainedMaxAbsValue hR hcR hu (fun y hy => (hId.at_pt hop h𝔰 (sp.sub R hR)).1 hy) hsR ha
  have hn2 : A.idealNorm s' z = a' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealNorm_eq_of_isAttainedMaxAbsValue hR hcR hu (fun y hy => (hId.at_pt hop h𝔰' (sp.sub R hR)).1 hy) (hs' R hR) ha'
  rw [hn1, hn2, e, mul_comm]

theorem stableIdealNormFormula_of_torusPresentationProperties (kk : Type u) [Field kk] [IsAlgClosed kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) (hCoeffPreservationProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE)
    (hIcS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g := by
  intro A L B s hB I hI
  obtain ⟨sp, 𝔰, hHor, h𝔰, hc𝔰, hDn, hX⟩ := hB.sp
  have hIV : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰) I := hX ▸ hI.1.1
  have hcI : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰) I (Desingularization.LogRegularModels.pullback sp.𝒳 L.uniformizerIdeal) := by
    intro S hS
    have h := hI.1.2.2 S (hX ▸ hS)
    have hS0 := hS
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hS0
    have e1 : Desingularization.LogRegularModels.pullback sp.𝒳 L.uniformizerIdeal S = Desingularization.LogRegularModels.spanIn S {L.formUniformizer} := Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates sp.𝒳 L.formUniformizer S ⟨R₁, hR₁, hd⟩
    have e2 : Desingularization.LogRegularModels.pullback B.F.X B.F.π S = Desingularization.LogRegularModels.spanIn S {L.formUniformizer} := by
      rw [B.hπ]; exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B.F.X L.formUniformizer S ⟨S, hX ▸ hS, ⟨le_rfl, subset_rfl⟩⟩
    rw [e1]
    rw [e2] at h
    exact h
  obtain ⟨d, hIdl', hcos', hnbl', hpull'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_normalizedBlowup_eq_normalizedBlowup_comp kk sp.var h𝔰 hIV (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isCoherentIdeal_uniformizerIdeal sp) hc𝔰 hcI
  rw [← hX] at hIdl' hcos' hnbl' hpull'
  obtain ⟨s', hIdlS, hcosS, hDn', hs'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsIdealWithLevelForm kk g A.K L A.variety sp _ A.F.var hIdl' hcos'
  refine ⟨s', d + 1, sp, _, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isStableIdeal_of_families_stable hTS A hIdlS hcosS (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.keeps_of_isIdealForm_extendByClosure hTS hCoeffPreservationProperties hB h𝔰 hDn hX hI (d + 1) s' hDn' hs')
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.families_stable_of_levelModel Desingularization.SemistableReduction.LevelSubrings.integralClosureIdealCommutesForm hBS hVS hCoeffPreservationProperties hIcS hB h𝔰 hDn hX hI d hpull' s' hDn' hs'), hHor, hIdl', hcos', hDn', hnbl'.symm,
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealNorm_eq_mul_pow_of_isLevelCenter h𝔰 hDn hX hI d hIdl' hpull' s' hs'⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
