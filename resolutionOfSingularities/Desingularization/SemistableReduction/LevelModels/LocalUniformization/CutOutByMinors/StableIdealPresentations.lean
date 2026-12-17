import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MapsCoeffsIntoSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isLocalSubalgebra_of_mem (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

lemma isPoint_of_mem (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

lemma isOpenIn_self (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

lemma exists_eq_presentation_of_mem_presentationsAt (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (m : PresentationFamily X) {R : Subalgebra vk.integer K}
    (hR : R ∈ X) {p : LocalPresentation vk K} (hp : p ∈ m.presentationsAt R) : ∃ i, p = m.p i ∧ R ∈ spec (m.A i) := by
  obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hp
  have h0 : R₀ ∈ X := (m.chart i).2.1 hR₀
  have e : R = R₀ := hV.dom_eq hX hR h0 (isLocalSubalgebra_of_mem hB hV hX hR) ⟨le_rfl, subset_rfl⟩ hdom
  exact ⟨i, rfl, e ▸ hR₀⟩

lemma mapsCoeffsInto_of_mem_presentationsAt (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (m : PresentationFamily X)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) {p : LocalPresentation vk K} (hp : p ∈ m.presentationsAt R) : MapsCoeffsInto p.τ (R : Set K) := by
  obtain ⟨i, rfl, hRs⟩ := exists_eq_presentation_of_mem_presentationsAt hB hV hX m hR hp
  exact hK.kloc (m.p i).τ (m.p i).id0 (hK.kalg (m.chart i).2.2.1).1 (hB.spec_iff.1 hRs).2

lemma mem_presentationsAt_of_le (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (m : PresentationFamily X)
    {R ξ : Subalgebra vk.integer K} (hR : R ∈ X) (hξ : ξ ∈ X) (hle : R ≤ ξ) {p : LocalPresentation vk K} (hp : p ∈ m.presentationsAt R) :
    p ∈ m.presentationsAt ξ := by
  obtain ⟨i, rfl, hRs⟩ := exists_eq_presentation_of_mem_presentationsAt hB hV hX m hR hp
  have h1 : ξ ∈ spec R := (hV.gen hX hR).2 ⟨hξ, hle⟩
  exact ⟨i, rfl, ξ, hB.trans hRs h1, le_rfl, subset_rfl⟩

lemma mem_integralClosure_of_mem (hIc : IntegralClosureOfIdealProperties vk) {R : Subalgebra vk.integer K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S :=
  hIc.span.2.2.1 (Submodule.subset_span h)

lemma mem_radical_of_mem {R : Subalgebra vk.integer K} {S : Set K} {x : K} (hR : x ∈ R) (h : x ∈ S) : x ∈ radical R S :=
  ⟨hR, 1, by rw [pow_one]; exact Submodule.subset_span h⟩
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma mapsCoeffsInto_torusPresentation_or_families (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) (A : LocalizedFrame vk) :
    ∀ R ∈ A.variety, ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt R) → MapsCoeffsInto p.τ (R : Set A.K) := by
  rintro R hR p (rfl | ⟨m, -, hp⟩)
  · exact hT.keeps_sp A.c.isTor A.F.inv R hR
  · exact mapsCoeffsInto_of_mem_presentationsAt hB hV hK A.F.var m hR hp

lemma isHomogeneousIdeal_of_isStrictlyStable (hT : TorusPresentationProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (hJ : IsCoherentIdealSheaf A.variety J) (h : IsStrictlyStable A.c J) :
    A.F.G.IsHomogeneousIdeal A.variety J :=
  (hT.invIdl_iff A.c.isTor A.F.inv hJ).2 fun R hR => h R hR _ (Or.inl rfl)

lemma torusPresentation_mapsCoeffsInto (hT : TorusPresentationProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (hJ : A.IsStableIdeal J) :
    ∀ R ∈ A.variety, MapsCoeffsInto A.c.tor.τ (J R) :=
  (hT.invIdl_iff A.c.isTor A.F.inv hJ.1.1).1 hJ.1.2.1

lemma isStableIdeal_of_isStrictlyStable (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hT : TorusPresentationProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (hJ : IsCoherentIdealSheaf A.variety J)
    (hc : IsCosupportedIn A.variety J A.F.π) (hs : IsStrictlyStable A.c J) : A.IsStableIdeal J := by
  refine ⟨⟨hJ, isHomogeneousIdeal_of_isStrictlyStable hT A hJ hs, fun R hR => ?_⟩, fun m hm R hR p hp f hf d => ?_⟩
  · rw [hI.pull_self A.F.var A.F.idl hR]; exact hc R hR
  · exact mem_integralClosure_of_mem hIc (hs R hR p (Or.inr ⟨m, hm, hp⟩) f hf d)

lemma isStrictlyStable_of_isStableIdeal (hT : TorusPresentationProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (h : A.IsStableIdeal J)
    (hcl : ∀ R ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) ⊆ J R) : IsStrictlyStable A.c J := by
  rintro R hR p (rfl | ⟨m, hm, hp⟩)
  · exact torusPresentation_mapsCoeffsInto hT A h R hR
  · exact fun f hf d => hcl R hR (h.2 m hm R hR p hp f hf d)

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties
