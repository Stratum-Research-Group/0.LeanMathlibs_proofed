import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalizationVertical
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace LevelIdeal

section
variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]

theorem spanIn_subset_spanIn_of_le {A S : Subalgebra kk F} (h : A ≤ S) {T : Set F} :
    Desingularization.LogRegularModels.spanIn A T ⊆ Desingularization.LogRegularModels.spanIn S T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn (h r.2) hx

theorem isUnitIn_pow {S : Subalgebra kk F} {a : F} (ha : Desingularization.LogRegularModels.IsUnitIn S a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn S (a ^ n) := by
  induction n with
  | zero => exact ⟨by simpa using S.one_mem, by simp, by simpa using S.one_mem⟩
  | succ n ih => rw [pow_succ]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mul ih ha
end

theorem span_span_eq {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {R : Subalgebra vk.integer K} (T : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  show (Submodule.span R (Submodule.span R T : Set K) : Set K) = _
  rw [Submodule.span_eq]; rfl

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_isGeneratedOn_levelIdeal_of_not_mem_nonUnits {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K)
    {S0 : Subalgebra kk L.formField} (hS0 : S0 ∈ s.𝒳) (hh : L.formUniformizer ∉ Desingularization.LogRegularModels.nonUnits S0) :
    ∃ A T, Desingularization.LogRegularModels.IsAffineChart A ∧ S0 ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J) T ∧ ∃ f ∈ T, f ≠ 0 := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨⟨cs, -, -, hch, h𝒳⟩, -⟩ := s.var
  have hS0' := hS0; rw [h𝒳] at hS0'
  obtain ⟨chart, hA0, hS0A0⟩ := Set.mem_iUnion₂.1 hS0'
  have hsub : Desingularization.LogRegularModels.spec chart ⊆ s.𝒳 := by
    rw [h𝒳]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA0
  have hpA0 : L.formUniformizer ∈ chart := hB.mem_local.2 (fun R hR => s.pin R (hsub hR))
  obtain ⟨hc', hsp⟩ := hB.away_chart (hch chart hA0) hpA0 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_ne_zero L)
  have hU : Desingularization.LogRegularModels.IsUnitIn S0 L.formUniformizer := by
    by_contra h; exact hh ⟨s.pin S0 hS0, h⟩
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away chart L.formUniformizer, {1}, hc', by rw [hsp]; exact ⟨hS0A0, hU⟩,
    ⟨Set.singleton_subset_iff.2 (Subalgebra.one_mem _), fun R hR => ?_⟩, 1, rfl, one_ne_zero⟩
  rw [hsp] at hR
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_of_formUniformizer_not_mem_nonUnits L J (fun h => h.2 hR.2), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_one]

theorem exists_isGeneratedOn_levelIdeal_of_mem_nonUnits {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X J)
    {S0 : Subalgebra kk L.formField} (hS0 : S0 ∈ s.𝒳) (hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S0) :
    ∃ A T, Desingularization.LogRegularModels.IsAffineChart A ∧ S0 ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J) T ∧ ∃ f ∈ T, f ≠ 0 := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨R0, hR0X, hR0v, rfl⟩ := s.vert S0 hS0 hv
  have hPt0 := s.lev R0 hR0X hR0v
  obtain ⟨cs, -, hcs, hX⟩ := s.cov
  have hR0' := hR0X; rw [hX] at hR0'
  obtain ⟨A, hA, hR0A⟩ := Set.mem_iUnion₂.1 hR0'
  have hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  obtain ⟨hAc, hAL⟩ := hcs A hA
  obtain ⟨A', hA'c, hA'𝒳, hiff⟩ := s.chart A hAc hAX hAL
  obtain ⟨T, hTf, hTA, hT⟩ := hLev A hAc hAL hAX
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
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X J) : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J) := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties kk hB
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hB hG (Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties kk hB hG)
  apply hI.loc
  intro S hS
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.exists_isGeneratedOn_levelIdeal_of_mem_nonUnits s hc hLev hS hv
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.exists_isGeneratedOn_levelIdeal_of_not_mem_nonUnits s J hS hv
end

end LevelIdeal
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
