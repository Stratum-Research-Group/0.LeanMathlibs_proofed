import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithUnitDenominator
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealDefinedOver
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EquationalFlatness
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeSubalgebraRepresentation
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isChartDefinedOver_inf (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {D₁ D₂ : Subalgebra g.vE.integer K} (h₁ : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L D₁) (h₂ : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L D₂) :
    Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L (D₁ ⊓ D₂) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨n, c, u, hcu, e1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L _ x (le_of_eq h₁ hx.1)
    obtain ⟨n', d, w, hdw, e2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L _ x (le_of_eq h₂ hx.2)
    obtain ⟨m, e, U, he, hxe, hU1, hU2⟩ :=
      Desingularization.SemistableReduction.LevelSubrings.exists_common_combination_of_sum_eq_sum Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm L c (fun p => (hcu p).1) u d (fun q => (hdw q).1) w x e1 e2
    rw [hxe]
    refine Subalgebra.sum_mem _ fun j _ => ?_
    have hUj : U j ∈ L.comapSubalgebra (D₁ ⊓ D₂) := by
      obtain ⟨b, hb, eb⟩ := hU1 j
      obtain ⟨b', hb', eb'⟩ := hU2 j
      have m1 : U j ∈ L.comapSubalgebra D₁ := by
        rw [eb]
        exact Subalgebra.sum_mem _ fun p _ => mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L D₁ (hb p)) (hcu p).2
      have m2 : U j ∈ L.comapSubalgebra D₂ := by
        rw [eb']
        exact Subalgebra.sum_mem _ fun p _ => mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L D₂ (hb' p)) (hdw p).2
      exact ⟨m1, m2⟩
    exact mul_mem ((L.baseChangeSubalgebra _).algebraMap_mem (⟨e j, he j⟩ : g.vE.integer)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L hUj)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le L (fun b hb => hb)

theorem isChartDefinedOver_sInf (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {s : Set (Subalgebra g.vE.integer K)} (hs : s.Finite) (hne : s.Nonempty)
    (h : ∀ D ∈ s, Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L D) : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a t _ _ ih =>
    rw [sInf_insert]
    by_cases ht : t.Nonempty
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.isChartDefinedOver_inf L (h a (Set.mem_insert _ _)) (ih ht fun D hD => h D (Set.mem_insert_of_mem _ hD))
    · rw [Set.not_nonempty_iff_eq_empty.1 ht, sInf_empty, inf_top_eq]
      exact h a (Set.mem_insert _ _)

theorem le_away (A : Subalgebra g.vE.integer K) (f : K) : A ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isChartDefinedOver_away (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (h : L.formField) :
    Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (L.incl h)) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_mono L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mono L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.le_away A _)) (le_of_eq hA hx)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, ← map_inv₀]
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L ?_
      show L.incl h⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (L.incl h)
      rw [map_inv₀]
      exact Algebra.subset_adjoin (Or.inr rfl)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le L (fun b hb => hb)

theorem isChartDefinedOver_of_spec_subset_of_minimal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {T : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hT : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L T) {N : Subalgebra g.vE.integer K}
    (hSpecSubset : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec N ⊆ T) {σ : Set L.formField} (hσf : σ.Finite) (hσN : ∀ c ∈ σ, L.incl c ∈ N)
    (hN : ∀ D : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal D → (∀ c ∈ σ, L.incl c ∈ D) → N ≤ D) : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L N := by
  classical
  have hB := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨s, hsf, hs, hcov⟩ := hT
  set Hs : Subalgebra g.vE.integer K → Set K := fun A =>
    L.incl '' {h | h ∈ L.comapSubalgebra A ∧ h ≠ 0 ∧ σ ⊆ (Desingularization.SemistableReduction.BirationalAlgebra.away (L.comapSubalgebra A) h : Set L.formField)} with hHs
  have hHsub : ∀ A, Hs A ⊆ A := by
    rintro A _ ⟨h, hh, rfl⟩
    exact hh.1
  have hqc := fun A (hA : A ∈ s) => hB.qc (hs A hA).1 (hHsub A)
  choose! T' hT'sub hT'fin hT' using hqc
  set 𝒟 : Set (Subalgebra g.vE.integer K) := ⋃ A ∈ s, (fun f => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) '' (T' A) with h𝒟
  have h𝒟fin : 𝒟.Finite := hsf.biUnion fun A hA => (hT'fin A hA).image _
  have hprop : ∀ D ∈ 𝒟, Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L D ∧ N ≤ D := by
    intro D hD
    obtain ⟨A, hA, f, hf, rfl⟩ := Set.mem_iUnion₂.1 hD
    obtain ⟨h, ⟨hhA, hh0, hhσ⟩, rfl⟩ := hT'sub A hA hf
    have hi0 : L.incl h ≠ 0 := (map_ne_zero L.incl).2 hh0
    refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.isChartDefinedOver_away L (hs A hA).2 h, hN _ (hB.away_chart (hs A hA).1 hhA hi0).1.2.2 fun c hc => ?_⟩
    obtain ⟨n, hn⟩ := (hB0.mem_away hhA hh0).1 (hhσ hc)
    refine (hB.mem_away hhA hi0).2 ⟨n, ?_⟩
    rw [← map_pow, ← map_mul]
    exact hn
  have hkey : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec N, ∃ D ∈ 𝒟, D ≤ R := by
    intro R hR
    have hChartMemCover := hSpecSubset hR
    rw [hcov] at hChartMemCover
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hChartMemCover
    obtain ⟨𝔯, h𝔯, rfl⟩ := id hRA
    have hsp : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔯) ∈ Desingularization.LogRegularModels.spec (L.comapSubalgebra A) :=
      ⟨_, h𝔯.comap _, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L (hs A hA).2 h𝔯⟩
    have hNR : N ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔯 := (hB.spec_iff.1 hR).2.1
    obtain ⟨f, hfA, hfU, hfσ⟩ := hB0.spread hsp hσf (fun c hc => hNR (hσN c hc))
    obtain ⟨f', hf', hU'⟩ :=
      hT' A hA _ hRA ⟨L.incl f, ⟨f, ⟨hfA, hfU.2.1, hfσ⟩, rfl⟩, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isUnitIn_comapSubalgebra_iff L).1 hfU⟩
    refine ⟨_, Set.mem_iUnion₂.2 ⟨A, hA, f', hf', rfl⟩, Algebra.adjoin_le ?_⟩
    rintro x (hx | hx)
    · exact (hB.spec_iff.1 hRA).2.1 hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hU'.2.2
  have hne : 𝒟.Nonempty := by
    obtain ⟨D, hD, -⟩ := hkey _ ⟨⊥, Ideal.isPrime_bot, rfl⟩
    exact ⟨D, hD⟩
  have hEq : N = sInf 𝒟 := by
    apply le_antisymm
    · exact le_sInf fun D hD => (hprop D hD).2
    · intro x hx
      refine hB.mem_local.2 fun R hR => ?_
      obtain ⟨D, hD, hDR⟩ := hkey R hR
      exact hDR (sInf_le hD hx)
  rw [hEq]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.isChartDefinedOver_sInf L h𝒟fin hne fun D hD => (hprop D hD).1
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace
