import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.PrincipalPullSpanIn
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isOpenIn_self (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_refl _, fun _ hR => hV.pt hW hR⟩

lemma normalizedBlowup_liesOver (hB : SubalgebraSpectrumProperties k) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : LiesOver (Desingularization.LogRegularModels.normalizedBlowup W J) W := by
  intro _ h
  obtain ⟨R, hR, hd, _⟩ := exists_dominated_of_mem_normalizedBlowup hB h
  exact ⟨R, hR, hd⟩

lemma div_mem_of_mem_spanIn_singleton {R : Subalgebra k K} {t f : K} (hf : f ≠ 0) (h : t ∈ Desingularization.LogRegularModels.spanIn R {f}) : t / f ∈ R := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp h
  rwa [mul_div_cancel_right₀ r hf]

lemma exists_mem_generates_near (hB : SubalgebraSpectrumProperties k) {C₀ R₀ : Subalgebra k K} (hR₀ : R₀ ∈ Desingularization.LogRegularModels.spec C₀) {J : Desingularization.LogRegularModels.IdealSheaf k K} {Sa : Set K}
    (hSa : Sa ⊆ C₀) (hgen : ∀ R ∈ Desingularization.LogRegularModels.spec C₀, J R = Desingularization.LogRegularModels.spanIn R Sa) {f' : K} (hf' : f' ≠ 0)
    (hp : J R₀ = Desingularization.LogRegularModels.spanIn R₀ {f'}) :
    ∃ f ∈ Sa, f ≠ 0 ∧ (∀ t ∈ Sa, t / f ∈ R₀) ∧
      ∀ C : Subalgebra k K, C₀ ≤ C → (∀ t ∈ Sa, t / f ∈ C) → ∀ R ∈ Desingularization.LogRegularModels.spec C, R ∈ Desingularization.LogRegularModels.spec C₀ → J R = Desingularization.LogRegularModels.spanIn R {f} := by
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
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma exists_chart_isGeneratedOn_singletons (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) {A : LocalizedFrame k} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (ha : Desingularization.LogRegularModels.IsCoherentIdeal A.space a) (hb : Desingularization.LogRegularModels.IsCoherentIdeal A.space b) (hs : Desingularization.LogRegularModels.IsCoherentIdeal A.space (wallQuotientIdeal A N M a b))
    (hU : Desingularization.LogRegularModels.IsOpenSubspace (wallQuotientOpen A N M a b) (Desingularization.LogRegularModels.normalizedBlowup A.space (wallQuotientIdeal A N M a b))) {R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ wallQuotientOpen A N M a b) :
    ∃ C₁ : Subalgebra k A.K, Desingularization.LogRegularModels.IsAffineChart C₁ ∧ R₀ ∈ Desingularization.LogRegularModels.spec C₁ ∧ Desingularization.LogRegularModels.spec C₁ ⊆ wallQuotientOpen A N M a b ∧
      ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ IsGeneratedOn C₁ (Desingularization.LogRegularModels.pullback A.space a) {f₀} ∧ IsGeneratedOn C₁ (Desingularization.LogRegularModels.pullback A.space b) {g₀} := by
  obtain ⟨f', g', hf', hg', hpa, hpb⟩ := exists_pull_eq_spanIn_singleton_of_mem_wallQuotientOpen hB hI hN hs hR₀
  obtain ⟨C₀, hC₀, hR₀C, hC₀U⟩ := hU.2 R₀ hR₀
  have hvar := (hN.var A.F.var hs).1
  have hidl : ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space (wallQuotientIdeal A N M a b)) (Desingularization.LogRegularModels.pullback A.space J) := fun J hJ =>
    (hI.pull_idl A.F.var (isOpenIn_self hV hvar) (normalizedBlowup_liesOver hB _ _) hJ).1
  have hsub : Desingularization.LogRegularModels.spec C₀ ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space (wallQuotientIdeal A N M a b) := hC₀U.trans hU.1
  obtain ⟨Sa, hSaf, hSaC, -, hSa⟩ := hidl a ha C₀ hC₀ hsub
  obtain ⟨Sb, hSbf, hSbC, -, hSb⟩ := hidl b hb C₀ hC₀ hsub
  obtain ⟨f₀, hfS, hf0, hfq, hfC⟩ := exists_mem_generates_near hB hR₀C hSaC hSa hf' hpa
  obtain ⟨g₀, hgS, hg0, hgq, hgC⟩ := exists_mem_generates_near hB hR₀C hSbC hSb hg' hpb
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
  have hsp : ∀ R ∈ Desingularization.LogRegularModels.spec (away C₀ h), R ∈ Desingularization.LogRegularModels.spec C₀ := fun R hR => by
    rw [hspec] at hR
    exact hR.1
  refine ⟨away C₀ h, hC₁, by rw [hspec]; exact ⟨hR₀C, hhU⟩, fun R hR => hC₀U (hsp R hR), f₀, g₀, hf0, hg0,
    ⟨Set.singleton_subset_iff.mpr (hle (hSaC hfS)), fun R hR => hfC _ hle (fun t ht => hTh (Or.inl ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩,
    ⟨Set.singleton_subset_iff.mpr (hle (hSbC hgS)), fun R hR => hgC _ hle (fun t ht => hTh (Or.inr ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩⟩
end
end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
