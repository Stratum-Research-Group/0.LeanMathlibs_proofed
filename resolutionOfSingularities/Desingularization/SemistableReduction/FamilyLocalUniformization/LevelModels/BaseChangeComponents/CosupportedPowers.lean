import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.NormalizedBlowupMembership
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra.Localizations

theorem exists_pow_mem_of_span_le_radical {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks] (A : Subalgebra kk Ks) (T : Set Ks) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk Ks) (ϖ : Ks)
    (hϖ : ∀ R ∈ Desingularization.LogRegularModels.spec A, ϖ ∈ R) (hT : ∀ R ∈ Desingularization.LogRegularModels.spec A, 𝔍 R = Desingularization.LogRegularModels.spanIn R T)
    (hc : ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.spanIn R {ϖ} ⊆ Desingularization.LogRegularModels.radical R (𝔍 R)) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ R ∈ Desingularization.LogRegularModels.spec A, ϖ ^ n ∈ 𝔍 R := by
  have hϖA : ϖ ∈ A := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_forall_mem_spec.2 hϖ
  let I : Ideal A := (Submodule.span A T).comap (Algebra.linearMap A Ks)
  have hI : ∀ a : A, a ∈ I ↔ (a : Ks) ∈ Desingularization.LogRegularModels.spanIn A T := fun a => Iff.rfl
  have hrad : (⟨ϖ, hϖA⟩ : A) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hIp, hp⟩
    have hR : Desingularization.LogRegularModels.localizationAt A p ∈ Desingularization.LogRegularModels.spec A := ⟨p, hp, rfl⟩
    obtain ⟨-, n, hn⟩ := hc _ hR (Submodule.subset_span (Set.mem_singleton ϖ))
    rw [hT _ hR] at hn
    have hn' : ϖ ^ n ∈ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p) T := by
      have e : Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p) (Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p) T) = Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p) T :=
        congrArg (fun N : Submodule (Desingularization.LogRegularModels.localizationAt A p) Ks => (N : Set Ks)) (Submodule.span_eq _)
      rw [e] at hn
      exact hn
    obtain ⟨b, hbA, hbU, hb⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spanIn_iff_exists_isUnitIn_mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hp)).1 hn'
    have h1 : (⟨b, hbA⟩ : A) * (⟨ϖ, hϖA⟩ : A) ^ n ∈ p := hIp ((hI _).2 hb)
    rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd hbU ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hp ⟨b, hbA⟩).1 h2)
    · exact hp.mem_of_pow_mem n h2
  obtain ⟨N, hN⟩ := hrad
  have hN' : ϖ ^ N ∈ Desingularization.LogRegularModels.spanIn A T := (hI _).1 hN
  refine ⟨N, fun n hn R hR => ?_⟩
  rw [hT R hR, ← Nat.sub_add_cancel hn, pow_add]
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mul_mem_span (pow_mem (hϖ R hR) _) (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_span_of_le (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR) hN')

theorem powMemOfIsCosupportedInSpan : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowMemOfIsCosupportedInSpan.{u} := by
  intro kk _ Ks _ _ 𝒳 𝔍 ϖ hV hJ hϖ hc
  obtain ⟨s, hsf, -, hch, hW⟩ := hV.1
  have hsub : ∀ A ∈ s, Desingularization.LogRegularModels.spec A ⊆ 𝒳 := fun A hA => by
    rw [hW]
    exact Set.subset_biUnion_of_mem (u := Desingularization.LogRegularModels.spec) hA
  have h1 : ∀ A ∈ s, ∃ N : ℕ, ∀ n, N ≤ n → ∀ R ∈ Desingularization.LogRegularModels.spec A, ϖ ^ n ∈ 𝔍 R := by
    intro A hA
    obtain ⟨T, -, -, -, hT⟩ := hJ A (hch A hA) (hsub A hA)
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_mem_of_span_le_radical A T 𝔍 ϖ (fun R hR => hϖ R (hsub A hA hR)) hT
      (fun R hR => hc R (hsub A hA hR))
  choose! N hN using h1
  refine ⟨hsf.toFinset.sup N, fun n hn S hS => ?_⟩
  have hS' : S ∈ ⋃ A ∈ s, Desingularization.LogRegularModels.spec A := hW ▸ hS
  simp only [Set.mem_iUnion] at hS'
  obtain ⟨A, hA, hSA⟩ := hS'
  exact hN A hA n (le_trans (Finset.le_sup (hsf.mem_toFinset.2 hA)) hn) S hSA

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
