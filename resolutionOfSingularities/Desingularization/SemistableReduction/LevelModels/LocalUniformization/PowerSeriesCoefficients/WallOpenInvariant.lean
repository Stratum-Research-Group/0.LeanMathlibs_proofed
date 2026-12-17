import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousElements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PrincipalPullbacks
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma exists_mem_isUnitIn_div_of_pullbackIdeal_eq_span (hB : SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {D : Subalgebra vk.integer K} (hDX : spec D ⊆ X) {J : IdealSheaf vk K}
    {S : Set K} (hJ : ∀ R ∈ spec D, J R = span R S) {R' : Subalgebra vk.integer K'} (hl : CommutativeAlgebra.IsLocalSubalgebra R')
    (hD : D ≤ R'.comap (i.restrictScalars vk.integer)) {f' : K'} (hf' : f' ≠ 0) (h : pullbackIdeal i X J R' = span R' {f'}) :
    ∃ s ∈ S, i s ≠ 0 ∧ (∀ x ∈ S, i x / i s ∈ R') ∧ IsUnitIn R' (i s / f') := by
  rw [pullbackIdeal_eq_span_image_of_chart hB hV i hX hDX hJ hl hD] at h
  obtain ⟨t, ⟨s, hs, rfl⟩, ht0, hts⟩ := hB.gen_of_princ hl hf' h
  refine ⟨s, hs, ht0, fun x hx => div_mem_of_mem_span_singleton ht0 ?_, isUnitIn_div_of_span_eq ht0 hf' (hts.symm.trans h)⟩
  rw [← hts]
  exact Submodule.subset_span ⟨x, hx, rfl⟩
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma exists_affineChart_subset_wall (hB : SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hG : GradedSubalgebraProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K}
    (hc : IsCubeInOneVariable A B i μ N) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hΞ : B.IsStableIdeal Ξ)
    {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ wall A B i μ M a b Ξ) :
    ∃ E : Subalgebra vk.integer B.K, GlobalPrincipalization.IsAffineChart E ∧ B.F.G.IsHomogeneousSubalgebra E ∧ R' ∈ spec E ∧ spec E ⊆ wall A B i μ M a b Ξ := by
  obtain ⟨hnbl, f', g', hfa, hgb, hu'⟩ := hR'
  have hAX : IsSeparatedVariety A.variety := A.F.var
  have hBX : IsSeparatedVariety B.variety := B.F.var
  have hf'0 : f' ≠ 0 := by
    intro h0
    apply hu'.2.1
    rw [h0, div_zero]
  have hg'0 : g' ≠ 0 := by
    intro h0
    apply hu'.2.1
    rw [h0, mul_zero, zero_div]
  obtain ⟨E0, hE0c, hE0i, hR'E0, hE0sub⟩ :=
    (hN.var hBX hΞ.1.1).2.2.2 B.F.G B.F.inv hΞ.1.2.1 R' hnbl
  have hl : CommutativeAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.mp hR'E0).1
  obtain ⟨f0, -, ⟨R, hRX, hdR, -⟩, -, -⟩ := exists_pullbackIdeal_eq_span_singleton hB hl hf'0 hfa
  obtain ⟨D, hDc, hDi, hRD, hDX⟩ := A.F.inv R hRX
  have hDR' : D ≤ R'.comap (i.restrictScalars vk.integer) :=
    fun x hx => (dominates_comap i hdR).1 ((hB.spec_iff.mp hRD).2.1 hx)
  obtain ⟨Sa, hSaf, ⟨-, hSa⟩, hSah, -, -⟩ := hI.inv_fin ha.1.1 ha.1.2.1 hDc hDi hDX
  obtain ⟨Sb, hSbf, ⟨-, hSb⟩, hSbh, -, -⟩ := hI.inv_fin hb.1.1 hb.1.2.1 hDc hDi hDX
  obtain ⟨Gs, hGsf, hGsh, hDeq⟩ := hG.gens hDi hDc.1
  obtain ⟨sa, hsa, hsa0, hsaq, hua⟩ := exists_mem_isUnitIn_div_of_pullbackIdeal_eq_span hB hV i hAX hDX hSa hl hDR' hf'0 hfa
  obtain ⟨sb, hsb, hsb0, hsbq, hub⟩ := exists_mem_isUnitIn_div_of_pullbackIdeal_eq_span hB hV i hAX hDX hSb hl hDR' hg'0 hgb
  set u := μ ^ M * i sb / i sa with hu
  have hU : IsUnitIn R' u := by
    have : u = (μ ^ M * g' / f') * (i sb / g') * (i sa / f')⁻¹ := by
      rw [hu]
      field_simp
    rw [this]
    exact isUnitIn_mul (isUnitIn_mul hu' hub) (isUnitIn_inv hua)
  let T : Set B.K := i '' Gs ∪ (fun x => i x / i sa) '' Sa ∪ (fun x => i x / i sb) '' Sb ∪ {u, u⁻¹}
  have hTf : T.Finite :=
    (((hGsf.image _).union (hSaf.image _)).union (hSbf.image _)).union ((Set.finite_singleton _).insert _)
  have hGsD : ∀ x ∈ Gs, x ∈ D := fun x hx => by
    rw [hDeq]
    exact Algebra.subset_adjoin hx
  have hTR : T ⊆ R' := by
    rintro x (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hDR' (hGsD y hy)
    · exact hsaq y hy
    · exact hsbq y hy
    · rcases hx with rfl | rfl
      · exact hU.1
      · exact hU.2.2
  have hAh : ∀ x, CommutativeAlgebra.IsHomogeneous A.F.G x → CommutativeAlgebra.IsHomogeneous B.F.G (i x) := fun x hx => isHomogeneous_algHom hc hx
  have hsah := hAh sa (hSah sa hsa)
  have hsbh := hAh sb (hSbh sb hsb)
  have huh : CommutativeAlgebra.IsHomogeneous B.F.G u := isHomogeneous_div _ (isHomogeneous_mul _ (isHomogeneous_pow _ (isHomogeneous_mu hc) M) hsbh) hsah
  have hTh : ∀ x ∈ T, CommutativeAlgebra.IsHomogeneous B.F.G x := by
    rintro x (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hAh y (hGsh y hy)
    · exact isHomogeneous_div _ (hAh y (hSah y hy)) hsah
    · exact isHomogeneous_div _ (hAh y (hSbh y hy)) hsbh
    · rcases hx with rfl | rfl
      · exact huh
      · exact isHomogeneous_inv _ huh
  have hBi : B.F.G.IsHomogeneousSubalgebra (Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer B.K) : Set B.K) ∪ T)) :=
    hG.adjoin (isHomogeneousSubalgebra_bot _) hTh
  have hBeq : Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer B.K) : Set B.K) ∪ T) =
      Algebra.adjoin vk.integer T := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra vk.integer B.K) ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  have hBfg : (Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer B.K) : Set B.K) ∪ T)).FG := by
    rw [hBeq]
    exact ⟨hTf.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hBle : Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer B.K) : Set B.K) ∪ T) ≤ R' :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra vk.integer B.K) ≤ R') hx) hTR)
  obtain ⟨h, hhE, hhh, hhU, hBa⟩ := hG.spread hE0i hBi hBfg hR'E0 hBle
  have hTa : T ⊆ away E0 h := fun x hx => hBa (Algebra.subset_adjoin (Set.mem_union_right _ hx))
  obtain ⟨hac, hspec⟩ := hB.away_chart hE0c hhE hhU.2.1
  refine ⟨away E0 h, hac,
    hG.adjoin hE0i (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact isHomogeneous_inv _ hhh),
    by rw [hspec]; exact ⟨hR'E0, hhU⟩, ?_⟩
  intro R'' hR''
  have hR''a : away E0 h ≤ R'' := (hB.spec_iff.mp hR'').2.1
  rw [hspec] at hR''
  obtain ⟨hR''E0, -⟩ := hR''
  have hl'' : CommutativeAlgebra.IsLocalSubalgebra R'' := (hB.spec_iff.mp hR''E0).1
  have hT'' : ∀ x ∈ T, x ∈ R'' := fun x hx => hR''a (hTa hx)
  have hD'' : D ≤ R''.comap (i.restrictScalars vk.integer) := by
    rw [hDeq]
    exact Algebra.adjoin_le (fun x hx => show i x ∈ R'' from hT'' _ (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
  refine ⟨hE0sub hR''E0, i sa, i sb, ?_, ?_, ?_⟩
  · exact (pullbackIdeal_eq_span_image_of_chart hB hV i hAX hDX hSa hl'' hD'').trans
      (span_image_eq_span_singleton_of_div_mem i hsa (fun x hx => hT'' _ (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))) hsa0)
  · exact (pullbackIdeal_eq_span_image_of_chart hB hV i hAX hDX hSb hl'' hD'').trans
      (span_image_eq_span_singleton_of_div_mem i hsb (fun x hx => hT'' _ (Or.inl (Or.inr ⟨x, hx, rfl⟩))) hsb0)
  · exact ⟨hT'' u (Or.inr (Or.inl rfl)), hU.2.1, hT'' u⁻¹ (Or.inr (Or.inr rfl))⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PrincipalPullbacks

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem wallIsOpenInvariant_of_axioms (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hG : CommutativeAlgebra.GradedSubalgebraProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hN : CommutativeAlgebra.NormalizedBlowupProperties vk) :
    WallIsOpenInvariant vk := by
  intro A B i μ N M a b Ξ hc _ ha hb hΞ
  have key := fun R' (h : R' ∈ wall A B i μ M a b Ξ) => PrincipalPullbacks.exists_affineChart_subset_wall hB hV hG hI hN hc ha hb hΞ h
  refine ⟨⟨fun R h => h.1, fun R h => ?_⟩, fun R h => key R h⟩
  obtain ⟨E, hE, -, hRE, hEs⟩ := key R h
  exact ⟨E, hE, hRE, hEs⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
