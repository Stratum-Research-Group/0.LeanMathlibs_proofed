import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpanSingletonUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizationDomination
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h (i x) hx with hu | hu
  · exact Or.inl ((isUnitIn_comap_iff i R' x).2 hu)
  · exact Or.inr ((isUnitIn_comap_iff i R' (1 - x)).2 (by simpa using hu))

theorem pullbackIdeal_subset_of_dominates (i : K →ₐ[k] K') (X : ModelSpace vk K) (J : IdealSheaf vk K) {R R' : Subalgebra vk.integer K'}
    (h : Dominates R' R) : pullbackIdeal i X J R ⊆ pullbackIdeal i X J R' := by
  unfold pullbackIdeal
  refine span_subset_span h.1 ?_
  rintro _ ⟨R1, hR1, hd, f, hf, rfl⟩
  exact subset_span ⟨R1, hR1, dominates_trans h hd, f, hf, rfl⟩

theorem pullbackIdeal_subset_span_singleton (hv : VarietyProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (J : IdealSheaf vk K)
    {R1 : Subalgebra vk.integer K} {R R' : Subalgebra vk.integer K'} (hR1 : R1 ∈ X) (hloc : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)))
    (h1 : Dominates R' (R1.map (i.restrictScalars vk.integer))) (hRR' : Dominates R' R) {y : K'}
    (hJ : ∀ f ∈ J R1, i f ∈ span R' {y}) : pullbackIdeal i X J R ⊆ span R' {y} := by
  unfold pullbackIdeal
  refine span_subset_span hRR'.1 ?_
  rintro _ ⟨R2, hR2, hd, f, hf, rfl⟩
  have : R2 = R1 := hv.dom_eq hX hR2 hR1 hloc (dominates_comap_of_dominates_map i (dominates_trans hRR' hd))
    (dominates_comap_of_dominates_map i h1)
  subst this
  exact hJ f hf

theorem mem_normalizedBlowup_of_dominates (hb : SpecLocalizationProperties vk) (hn : NormalizedBlowupProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K}
    {R' R C T : Subalgebra vk.integer K} {S : Set K} {j : K} (hW : IsSeparatedVariety W) (hC : GlobalPrincipalization.IsAffineChart C) (hCW : spec C ⊆ W)
    (hRC : R ∈ spec C) (hS : IsGeneratedOn C J S) (hSf : S.Finite) (hRR' : Dominates R' R) (hloc : IsLocalSubalgebra R')
    (hnorm : IsNormal R') (hj : j ∈ J R) (hj0 : j ≠ 0) (hJ : J R ⊆ span R' {j}) (hT : R' ∈ spec T)
    (hTQ : ∀ Q : Subalgebra vk.integer K, R ≤ Q → IsNormal Q → Dominates R' Q → (∀ x ∈ J R, x / j ∈ Q) → T ≤ Q) :
    R' ∈ normalizedBlowup W J := by
  have hJR : J R = span R S := hS.2 R hRC
  have hSJ : S ⊆ J R := hJR ▸ subset_span
  have hspan : span R' S = span R' {j} := by
    apply Set.Subset.antisymm
    · exact span_subset_span le_rfl (fun s hs => hJ (hSJ hs))
    · refine span_subset_span le_rfl ?_
      rintro _ rfl
      exact span_subset_span hRR'.1 subset_span (hJR ▸ hj)
  obtain ⟨t, htS, ht0, ht⟩ := hb.gen_of_princ hloc hj0 hspan
  have hjt : span R' {j} = span R' {t} := hspan.symm.trans ht
  have hut : IsUnitIn R' (j / t) := isUnitIn_div_of_span_eq hj0 ht0 hjt
  have hCR : C ≤ R := ((hb.spec_iff).1 hRC).2.1
  have hSt : ∀ s ∈ S, s / t ∈ R' := fun s hs =>
    (mem_span_singleton_iff_div_mem ht0).1 (ht ▸ (subset_span hs : s ∈ span R' S))
  have hSN : ∀ s ∈ S, s / t ∈ normalizedBlowupChart C S t := fun s hs =>
    le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))
  have hCN : C ≤ normalizedBlowupChart C S t := fun x hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
  have hNc : GlobalPrincipalization.IsAffineChart (normalizedBlowupChart C S t) := (hn.blc_chart hC hSf).1
  have hNR' : normalizedBlowupChart C S t ≤ R' := by
    refine normalization_le hb (Algebra.adjoin_le ?_) hnorm
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hRR'.1 (hCR hx)
    · exact hSt s hs
  obtain ⟨Q, ⟨hQNormal, hdomQ⟩, -⟩ := hb.centre hloc hNR'
  have hQpt : IsPoint Q := ⟨_, hNc, hQNormal⟩
  obtain ⟨-, hQnorm, -⟩ := hb.pt hQpt
  have hNQ : normalizedBlowupChart C S t ≤ Q := ((hb.spec_iff).1 hQNormal).2.1
  have hRQ : R ≤ Q := by
    intro y hy
    obtain ⟨a, ha, b, hbC, hbu, rfl⟩ := ((hb.spec_iff).1 hRC).2.2 y hy
    have hbQ : IsUnitIn Q b := isUnitIn_of_dominates_of_mem hdomQ (hNQ (hCN hbC)) (isUnitIn_of_dominates hRR' hbu)
    rw [div_eq_mul_inv]
    exact Q.mul_mem (hNQ (hCN ha)) hbQ.2.2
  have hsQ : ∀ x ∈ J R, x / t ∈ Q := by
    intro x hx
    rw [hJR] at hx
    have : span R S ⊆ span Q {t} :=
      span_subset_span hRQ (fun s hs => (mem_span_singleton_iff_div_mem ht0).2 (hNQ (hSN s hs)))
    exact (mem_span_singleton_iff_div_mem ht0).1 (this hx)
  have hjtQ : IsUnitIn Q (j / t) := isUnitIn_of_dominates_of_mem hdomQ (hsQ j hj) hut
  have hJQ : ∀ x ∈ J R, x / j ∈ Q := by
    intro x hx
    have e : x / j = x / t * (j / t)⁻¹ := by field_simp
    rw [e]
    exact Q.mul_mem (hsQ x hx) hjtQ.2.2
  have hTQ' := hTQ Q hRQ hQnorm hdomQ hJQ
  have h1 : R' ∈ spec Q := hb.mid hT hTQ' hdomQ.1
  have h2 : R' ∈ spec (normalizedBlowupChart C S t) := hb.trans hQNormal h1
  exact ((hn.charts hW hCW hS).2 ⟨t, htS, ht0, h2⟩).1

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizationDomination
