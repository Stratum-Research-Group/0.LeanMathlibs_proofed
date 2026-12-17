import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealLevelForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace IdealExtension
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def IsLocallyGeneratedAtLevel (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Prop :=
  ∀ R ∈ X, ∃ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧
    ∃ T : Set L.formField, T.Finite ∧ T ⊆ (L.comapSubalgebra A : Set L.formField) ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, J R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' (L.incl '' T)

theorem exists_eq_span_image {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hLev : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.IsLocallyGeneratedAtLevel L X J) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    ∃ T : Set L.formField, T ⊆ (L.comapSubalgebra R : Set L.formField) ∧ J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T) := by
  obtain ⟨A, -, -, -, hRA, T, -, hTA, hT⟩ := hLev R hR
  obtain ⟨p, hp, rfl⟩ := hRA
  refine ⟨T, fun t ht => ?_, hT _ ⟨p, hp, rfl⟩⟩
  exact Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra p (hTA ht)

theorem span_eq_self {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hLev : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.IsLocallyGeneratedAtLevel L X J) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) = J R := by
  obtain ⟨T, -, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.exists_eq_span_image hLev hR
  rw [hT, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_span_eq]

theorem exists_isGeneratedOn_levelIdeal_of_mem_nonUnits {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.IsLocallyGeneratedAtLevel L X J)
    {S0 : Subalgebra kk L.formField} (hS0 : S0 ∈ s.𝒳) (hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S0) :
    ∃ A T, Desingularization.LogRegularModels.IsAffineChart A ∧ S0 ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J) T ∧ ∃ f ∈ T, f ≠ 0 := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨R0, hR0X, hR0v, rfl⟩ := s.vert S0 hS0 hv
  have hPt0 := s.lev R0 hR0X hR0v
  obtain ⟨A, hAc, hAL, hAX, hR0A, T, hTf, hTA, hT⟩ := hLev R0 hR0X
  obtain ⟨A', hA'c, hA'𝒳, hiff⟩ := s.chart A hAc hAX hAL
  have hfr := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.forall_mem_comapSubalgebra_exists_div_isUnitIn hiff
  choose! a ha u hu hU heq using fun t (ht : t ∈ T) => hfr t (hTA ht)
  have hT'A' : a '' T ⊆ (A' : Set L.formField) := by rintro _ ⟨t, ht, rfl⟩; exact ha t ht
  have hgen : ∀ S' ∈ Desingularization.LogRegularModels.spec A', L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S' → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J S' = Desingularization.LogRegularModels.spanIn S' (a '' T) := by
    intro S' hS' hvS'
    obtain ⟨hRA, -, hRv, hRPt, hdn, hleS⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.baseChangeLocalization_mem_spec_and_isVertical s hAL hiff hS' (hA'𝒳 hS') hvS'
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_comapSet_of_formUniformizer_mem_nonUnits L J hvS', hT _ hRA, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanImage_spanIn, hdn,
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.finiteFieldOfDefinition kk g K L (L.baseChangeLocalization S') (Or.inr ⟨hRv, hRPt⟩) _ (by rw [hdn]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_spanIn_eq T)]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_eq_spanIn_image_of_eq_div_isUnitIn a u heq (fun t ht => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mono hleS (hU t ht))
  obtain ⟨p0, hp0, rfl⟩ := hR0A
  have hS0A' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.comapSubalgebra_localizationAt_mem_spec hAL hiff hp0
  have hspanJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0) (J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0)) = J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0) := by
    rw [hT _ ⟨p0, hp0, rfl⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_span_eq]
  obtain ⟨M, hM⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.exists_pow_formUniformizer_mem_of_mem_radical L hspanJ (hc _ hR0X (Submodule.subset_span rfl))
  have hM' : L.formUniformizer ^ M ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0)) (a '' T) := by
    rw [← hgen _ hS0A' hv, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_comapSet_of_formUniformizer_mem_nonUnits L J hv, ← hPt0]; exact hM
  obtain ⟨b, hbA', hbU, hb⟩ := (hB.span_loc (hB.spec_iff.1 hS0A').2).1 hM'
  obtain ⟨hc'', hsp''⟩ := hB.away_chart hA'c hbA' hbU.2.1
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A' b, a '' T, hc'', by rw [hsp'']; exact ⟨hS0A', hbU⟩,
    ⟨fun x hx => Algebra.subset_adjoin (Or.inl (hT'A' hx)), fun S' hS' => ?_⟩, ?_⟩
  · rw [hsp''] at hS'
    obtain ⟨hS'A', hbS'⟩ := hS'
    have hA'S' : A' ≤ S' := (hB.spec_iff.1 hS'A').2.1
    have hMS' : L.formUniformizer ^ M ∈ Desingularization.LogRegularModels.spanIn S' (a '' T) := by
      have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_subset_spanIn_of_le hA'S' hb
      have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn hbS'.2.2 h1
      rwa [← mul_assoc, inv_mul_cancel₀ hbS'.2.1, one_mul] at h2
    by_cases hvS' : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S'
    · exact hgen S' hS'A' hvS'
    · have hUS' : Desingularization.LogRegularModels.IsUnitIn S' L.formUniformizer := by
        by_contra h; exact hvS' ⟨s.pin S' (hA'𝒳 hS'A'), h⟩
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_of_formUniformizer_not_mem_nonUnits L J hvS', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_eq_of_isUnitIn_mem (fun x hx => hA'S' (hT'A' hx)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_pow hUS' M) hMS']
  · by_contra h
    push Not at h
    have hbot : Submodule.span (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0)) (a '' T) = ⊥ := Submodule.span_eq_bot.2 h
    have : L.formUniformizer ^ M = 0 := by
      have := hM'; unfold Desingularization.LogRegularModels.spanIn at this; rw [hbot] at this; simpa using this
    exact pow_ne_zero M (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_ne_zero L) this

theorem levelIdeal_isCoherentIdeal {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.IsLocallyGeneratedAtLevel L X J) : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J) := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties kk hB
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hB hG (Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties kk hB hG)
  apply hI.loc
  intro S hS
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.exists_isGeneratedOn_levelIdeal_of_mem_nonUnits s hc hLev hS hv
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.exists_isGeneratedOn_levelIdeal_of_not_mem_nonUnits s J hS hv

theorem levelIdeal_isCosupportedIn {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.IsLocallyGeneratedAtLevel L X J) :
    Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J) L.uniformizerIdeal := by
  intro S hS x hx
  obtain ⟨c, hc', rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul S L.formUniformizer x).1 hx
  have hpS := s.pin S hS
  refine ⟨S.mul_mem hc' hpS, ?_⟩
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · have hv' := hv
    obtain ⟨R, hRX, hRv, rfl⟩ := s.vert S hS hv
    have hPt := s.lev R hRX hRv
    obtain ⟨M, hM⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.exists_pow_formUniformizer_mem_of_mem_radical L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.span_eq_self hLev hRX) (hc R hRX (Submodule.subset_span rfl))
    refine ⟨M, ?_⟩
    rw [mul_pow]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn (pow_mem hc' M) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem ?_)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_comapSet_of_formUniformizer_mem_nonUnits L J hv', ← hPt]; exact hM
  · refine ⟨0, ?_⟩
    rw [pow_zero, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_of_formUniformizer_not_mem_nonUnits L J hv]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem S.one_mem

theorem isIdealDefinedOver_and_levelIdeal_eq_comapSet {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.IsLocallyGeneratedAtLevel L X J) :
    ∀ R ∈ X, Desingularization.SemistableReduction.LevelSubrings.IsIdealDefinedOver L R (J R) ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J (L.comapSubalgebra R) = L.comapSet (J R) := by
  intro R hR
  obtain ⟨T, hTR, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.exists_eq_span_image hLev hR
  have hspan := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.span_eq_self hLev hR
  refine ⟨subset_antisymm ?_ ?_, ?_⟩
  · rw [hT]
    show (Submodule.span R (L.incl '' T) : Set K) ⊆
      (Submodule.span R (L.incl '' (L.incl ⁻¹' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T))) : Set K)
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_mono (Set.image_mono fun t ht => ?_)
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  · show (Submodule.span R (L.incl '' (L.incl ⁻¹' J R)) : Set K) ⊆ J R
    calc _ ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) := by
          show (Submodule.span R (L.incl '' (L.incl ⁻¹' J R)) : Set K) ⊆ (Submodule.span R (J R) : Set K)
          rw [SetLike.coe_subset_coe]
          exact Submodule.span_mono (Set.image_preimage_subset _ _)
      _ = J R := hspan
  · by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_comapSet_of_formUniformizer_mem_nonUnits L J (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_nonUnits_of_isVertical L hv), ← s.lev R hR hv]
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_of_formUniformizer_not_mem_nonUnits L J (fun h => h.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_isUnitIn_of_not_isVertical L hv))]
      have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
        by_contra h; exact hv ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem R, h⟩
      have hsub : J R ⊆ R := by rw [hT]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_subset (by rintro _ ⟨t, ht, rfl⟩; exact hTR ht)
      obtain ⟨-, n, hn⟩ := hc R hR (Submodule.subset_span rfl)
      rw [hspan] at hn
      have h1 : (1 : K) ∈ J R := by
        have : (1 : K) = ((algebraMap g.Eb K g.π)⁻¹) ^ n * (algebraMap g.Eb K g.π) ^ n := by
          rw [← mul_pow, inv_mul_cancel₀ hU.2.1, one_pow]
        rw [this, ← hspan]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_span (R.pow_mem hU.2.2 n) (by rw [hspan]; exact hn)
      have hJR : J R = R := by
        apply subset_antisymm hsub
        intro x hx
        rw [← hspan, show x = x * 1 by rw [mul_one]]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_span hx (by rw [hspan]; exact h1)
      rw [hJR]; rfl

theorem exists_isIdealForm {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.IsLocallyGeneratedAtLevel L X J) :
    ∃ 𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField, Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 ∧ Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal ∧ Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍 := by
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.levelIdeal_isCoherentIdeal s hc hLev, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.levelIdeal_isCosupportedIn s hc hLev, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.isIdealDefinedOver_and_levelIdeal_eq_comapSet s hc hLev, fun S _ hU => ?_⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_of_formUniformizer_not_mem_nonUnits L J (fun h => h.2 hU)]
  exact S.one_mem

end IdealExtension
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
