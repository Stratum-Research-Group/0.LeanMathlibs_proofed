import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PrincipalProductSpans
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_refl _, fun _ hR => hV.pt hW hR⟩

lemma liesOver_normalizedBlowup (hB : SubalgebraSpecProperties k) (W : BirationalSpace k K) (J : IdealSheaf k K) : LiesOver (normalizedBlowup W J) W :=
  fun _ h => let ⟨R, hR, hd, _⟩ := exists_of_mem_normalizedBlowup hB h; ⟨R, hR, hd⟩

lemma div_mem_of_mem_spanIn_singleton {R : Subalgebra k K} {t f : K} (hf : f ≠ 0) (h : t ∈ spanIn R {f}) : t / f ∈ R := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp h
  rwa [mul_div_cancel_right₀ r hf]

lemma exists_single_generator_of_principal_at (hB : SubalgebraSpecProperties k) {C₀ R₀ : Subalgebra k K} (hR₀ : R₀ ∈ spec C₀) {J : IdealSheaf k K} {Sa : Set K}
    (hSa : Sa ⊆ C₀) (hgen : ∀ R ∈ spec C₀, J R = spanIn R Sa) {f' : K} (hf' : f' ≠ 0)
    (hp : J R₀ = spanIn R₀ {f'}) :
    ∃ f ∈ Sa, f ≠ 0 ∧ (∀ t ∈ Sa, t / f ∈ R₀) ∧
      ∀ C : Subalgebra k K, C₀ ≤ C → (∀ t ∈ Sa, t / f ∈ C) → ∀ R ∈ spec C, R ∈ spec C₀ → J R = spanIn R {f} := by
  have hl : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hR₀).1
  obtain ⟨f, hfS, hf0, hfs⟩ := hB.gen_of_princ hl hf' ((hgen R₀ hR₀).symm.trans hp)
  refine ⟨f, hfS, hf0, fun t ht => div_mem_of_mem_spanIn_singleton hf0 (hfs ▸ subset_spanIn ht), ?_⟩
  intro C hC hq R hRC hR0
  rw [hgen R hR0]
  refine spanIn_eq_spanIn_singleton_of_mem hfS fun t ht => ?_
  rw [mem_spanIn_singleton]
  exact ⟨t / f, le_of_mem_spec hRC (hq t ht), (div_mul_cancel₀ t hf0).symm⟩
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_affineChart_isGeneratedOn_pullback (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {A : LocalizedFrame k} {N M : ℕ} {a b : IdealSheaf k A.K}
    (ha : IsCoherentIdeal A.space a) (hb : IsCoherentIdeal A.space b) (hs : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b))
    (hU : IsOpenIn (quotientOpen A N M a b) (normalizedBlowup A.space (quotientCenterIdeal A N M a b))) {R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ quotientOpen A N M a b) :
    ∃ C₁ : Subalgebra k A.K, GlobalPresentations.IsAffineChart C₁ ∧ R₀ ∈ spec C₁ ∧ spec C₁ ⊆ quotientOpen A N M a b ∧
      ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ IsGeneratedOn C₁ (pullback A.space a) {f₀} ∧ IsGeneratedOn C₁ (pullback A.space b) {g₀} := by
  obtain ⟨f', g', hf', hg', hpa, hpb⟩ := exists_pullback_eq_spanIn_singleton_of_mem_quotientOpen hB hI hN hs hR₀
  obtain ⟨C₀, hC₀, hR₀C, hC₀U⟩ := hU.2 R₀ hR₀
  have hvar := (hN.var A.F.var hs).1
  have hidl : ∀ J, IsCoherentIdeal A.space J → IsCoherentIdeal (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) (pullback A.space J) := fun J hJ =>
    (hI.pull_idl A.F.var (isOpenIn_self hV hvar) (liesOver_normalizedBlowup hB _ _) hJ).1
  have hsub : spec C₀ ⊆ normalizedBlowup A.space (quotientCenterIdeal A N M a b) := hC₀U.trans hU.1
  obtain ⟨Sa, hSaf, hSaC, -, hSa⟩ := hidl a ha C₀ hC₀ hsub
  obtain ⟨Sb, hSbf, hSbC, -, hSb⟩ := hidl b hb C₀ hC₀ hsub
  obtain ⟨f₀, hfS, hf0, hfq, hfC⟩ := exists_single_generator_of_principal_at hB hR₀C hSaC hSa hf' hpa
  obtain ⟨g₀, hgS, hg0, hgq, hgC⟩ := exists_single_generator_of_principal_at hB hR₀C hSbC hSb hg' hpb
  let T : Set A.K := (fun t => t / f₀) '' Sa ∪ (fun t => t / g₀) '' Sb
  have hTf : T.Finite := (hSaf.image _).union (hSbf.image _)
  have hTR : T ⊆ R₀ := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hfq t ht
    · exact hgq t ht
  obtain ⟨h, hh, hhU, hTh⟩ := hB.spread hR₀C hTf hTR
  have hh0 : h ≠ 0 := hhU.2.1
  obtain ⟨hC₁, hspec⟩ := hB.away_chart hC₀ hh hh0
  have hle : C₀ ≤ localizationAway C₀ h := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hsp : ∀ R ∈ spec (localizationAway C₀ h), R ∈ spec C₀ := fun R hR => by rw [hspec] at hR; exact hR.1
  refine ⟨localizationAway C₀ h, hC₁, by rw [hspec]; exact ⟨hR₀C, hhU⟩, fun R hR => hC₀U (hsp R hR), f₀, g₀, hf0, hg0,
    ⟨Set.singleton_subset_iff.mpr (hle (hSaC hfS)), fun R hR => hfC _ hle (fun t ht => hTh (Or.inl ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩,
    ⟨Set.singleton_subset_iff.mpr (hle (hSbC hgS)), fun R hR => hgC _ hle (fun t ht => hTh (Or.inr ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
