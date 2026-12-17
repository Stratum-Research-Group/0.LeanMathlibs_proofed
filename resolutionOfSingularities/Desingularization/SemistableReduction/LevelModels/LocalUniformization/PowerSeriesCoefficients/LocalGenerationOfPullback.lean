import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpanProducts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isOpenSubspace_self (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_refl _, fun _ hR => hV.pt hW hR⟩

lemma isOver_normalizedBlowup (hB : SpecLocalizationProperties vk) (W : ModelSpace vk K) (J : IdealSheaf vk K) : IsOver (normalizedBlowup W J) W :=
  fun _ h => let ⟨R, hR, hd, _⟩ := exists_of_mem_normalizedBlowup hB h; ⟨R, hR, hd⟩

lemma div_mem_of_mem_span_singleton {R : Subalgebra vk.integer K} {t f : K} (hf : f ≠ 0) (h : t ∈ span R {f}) : t / f ∈ R := by
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp h
  rwa [mul_div_cancel_right₀ r hf]

lemma exists_mem_generates_near_of_principal (hB : SpecLocalizationProperties vk) {C₀ R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ spec C₀) {J : IdealSheaf vk K} {Sa : Set K}
    (hSa : Sa ⊆ C₀) (hgen : ∀ R ∈ spec C₀, J R = span R Sa) {f' : K} (hf' : f' ≠ 0)
    (hp : J R₀ = span R₀ {f'}) :
    ∃ f ∈ Sa, f ≠ 0 ∧ (∀ t ∈ Sa, t / f ∈ R₀) ∧
      ∀ C : Subalgebra vk.integer K, C₀ ≤ C → (∀ t ∈ Sa, t / f ∈ C) → ∀ R ∈ spec C, R ∈ spec C₀ → J R = span R {f} := by
  have hl : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hR₀).1
  obtain ⟨f, hfS, hf0, hfs⟩ := hB.gen_of_princ hl hf' ((hgen R₀ hR₀).symm.trans hp)
  refine ⟨f, hfS, hf0, fun t ht => div_mem_of_mem_span_singleton hf0 (hfs ▸ subset_span ht), ?_⟩
  intro C hC hq R hRC hR0
  rw [hgen R hR0]
  refine span_eq_span_singleton_of_mem hfS fun t ht => ?_
  rw [mem_span_singleton]
  exact ⟨t / f, le_of_mem_spec hRC (hq t ht), (div_mul_cancel₀ t hf0).symm⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma exists_affineChart_isGeneratedOn_pullback (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) {A : LocalizedFrame vk} {N M : ℕ} {a b : IdealSheaf vk A.K}
    (ha : IsCoherentIdealSheaf A.variety a) (hb : IsCoherentIdealSheaf A.variety b) (hs : IsCoherentIdealSheaf A.variety (wallQuotientIdeal A N M a b))
    (hU : IsOpenSubspace (wallQuotientOpen A N M a b) (normalizedBlowup A.variety (wallQuotientIdeal A N M a b))) {R₀ : Subalgebra vk.integer A.K} (hR₀ : R₀ ∈ wallQuotientOpen A N M a b) :
    ∃ C₁ : Subalgebra vk.integer A.K, GlobalPrincipalization.IsAffineChart C₁ ∧ R₀ ∈ spec C₁ ∧ spec C₁ ⊆ wallQuotientOpen A N M a b ∧
      ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ IsGeneratedOn C₁ (pullback A.variety a) {f₀} ∧ IsGeneratedOn C₁ (pullback A.variety b) {g₀} := by
  obtain ⟨f', g', hf', hg', hpa, hpb⟩ := exists_pullback_eq_span_singleton_of_mem_wallQuotientOpen hB hI hN hs hR₀
  obtain ⟨C₀, hC₀, hR₀C, hC₀U⟩ := hU.2 R₀ hR₀
  have hvar := (hN.var A.F.var hs).1
  have hidl : ∀ J, IsCoherentIdealSheaf A.variety J → IsCoherentIdealSheaf (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)) (pullback A.variety J) := fun J hJ =>
    (hI.pull_idl A.F.var (isOpenSubspace_self hV hvar) (isOver_normalizedBlowup hB _ _) hJ).1
  have hsub : spec C₀ ⊆ normalizedBlowup A.variety (wallQuotientIdeal A N M a b) := hC₀U.trans hU.1
  obtain ⟨Sa, hSaf, hSaC, -, hSa⟩ := hidl a ha C₀ hC₀ hsub
  obtain ⟨Sb, hSbf, hSbC, -, hSb⟩ := hidl b hb C₀ hC₀ hsub
  obtain ⟨f₀, hfS, hf0, hfq, hfC⟩ := exists_mem_generates_near_of_principal hB hR₀C hSaC hSa hf' hpa
  obtain ⟨g₀, hgS, hg0, hgq, hgC⟩ := exists_mem_generates_near_of_principal hB hR₀C hSbC hSb hg' hpb
  let T : Set A.K := (fun t => t / f₀) '' Sa ∪ (fun t => t / g₀) '' Sb
  have hTf : T.Finite := (hSaf.image _).union (hSbf.image _)
  have hTR : T ⊆ R₀ := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hfq t ht
    · exact hgq t ht
  obtain ⟨h, hh, hhU, hTh⟩ := hB.spread hR₀C hTf hTR
  have hh0 : h ≠ 0 := hhU.2.1
  obtain ⟨hC₁, hspec⟩ := hB.away_chart hC₀ hh hh0
  have hle : C₀ ≤ away C₀ h := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hsp : ∀ R ∈ spec (away C₀ h), R ∈ spec C₀ := fun R hR => by rw [hspec] at hR; exact hR.1
  refine ⟨away C₀ h, hC₁, by rw [hspec]; exact ⟨hR₀C, hhU⟩, fun R hR => hC₀U (hsp R hR), f₀, g₀, hf0, hg0,
    ⟨Set.singleton_subset_iff.mpr (hle (hSaC hfS)), fun R hR => hfC _ hle (fun t ht => hTh (Or.inl ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩,
    ⟨Set.singleton_subset_iff.mpr (hle (hSbC hgS)), fun R hR => hgC _ hle (fun t ht => hTh (Or.inr ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
