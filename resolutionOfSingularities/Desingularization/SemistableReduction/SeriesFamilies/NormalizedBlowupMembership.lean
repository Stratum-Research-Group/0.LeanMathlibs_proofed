import Desingularization.SemistableReduction.SeriesFamilies.SpanInSingleton
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedBlowupDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with hu | hu
  · exact Or.inl ((isUnit_comap_iff i R' x).2 hu)
  · exact Or.inr ((isUnit_comap_iff i R' (1 - x)).2 (by simpa using hu))

theorem pullAlong_subset_of_dominates (i : K →ₐ[k] K') (X : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) {R R' : Subalgebra k K'}
    (h : Desingularization.LogRegularModels.Dominates R' R) : pullAlong i X J R ⊆ pullAlong i X J R' := by
  unfold pullAlong
  refine spanIn_subset_spanIn h.1 ?_
  rintro _ ⟨R1, hR1, hd, f, hf, rfl⟩
  exact subset_spanIn ⟨R1, hR1, dominates_trans h hd, f, hf, rfl⟩

theorem pullAlong_subset_spanIn_singleton (hv : NormalVarietyProperties k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (J : Desingularization.LogRegularModels.IdealSheaf k K)
    {R1 : Subalgebra k K} {R R' : Subalgebra k K'} (hR1 : R1 ∈ X) (hloc : IsLocalSubalgebra (R'.comap i))
    (h1 : Desingularization.LogRegularModels.Dominates R' (R1.map i)) (hRR' : Desingularization.LogRegularModels.Dominates R' R) {y : K'}
    (hJ : ∀ f ∈ J R1, i f ∈ Desingularization.LogRegularModels.spanIn R' {y}) : pullAlong i X J R ⊆ Desingularization.LogRegularModels.spanIn R' {y} := by
  unfold pullAlong
  refine spanIn_subset_spanIn hRR'.1 ?_
  rintro _ ⟨R2, hR2, hd, f, hf, rfl⟩
  have : R2 = R1 := hv.dom_eq hX hR2 hR1 hloc (dominates_comap_of_dominates_map i (dominates_trans hRR' hd))
    (dominates_comap_of_dominates_map i h1)
  subst this
  exact hJ f hf

theorem mem_normalizedBlowup_of_isGeneratedOn (hb : SubalgebraSpectrumProperties k) (hn : NormalizedBlowupChartDescription k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}
    {R' R C T : Subalgebra k K} {S : Set K} {j : K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hC : Desingularization.LogRegularModels.IsAffineChart C) (hCW : Desingularization.LogRegularModels.spec C ⊆ W)
    (hRC : R ∈ Desingularization.LogRegularModels.spec C) (hS : IsGeneratedOn C J S) (hSf : S.Finite) (hRR' : Desingularization.LogRegularModels.Dominates R' R) (hloc : IsLocalSubalgebra R')
    (hnorm : IsNormal R') (hj : j ∈ J R) (hj0 : j ≠ 0) (hJ : J R ⊆ Desingularization.LogRegularModels.spanIn R' {j}) (hT : R' ∈ Desingularization.LogRegularModels.spec T)
    (hTQ : ∀ Q : Subalgebra k K, R ≤ Q → IsNormal Q → Desingularization.LogRegularModels.Dominates R' Q → (∀ x ∈ J R, x / j ∈ Q) → T ≤ Q) :
    R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J := by
  have hJR : J R = Desingularization.LogRegularModels.spanIn R S := hS.2 R hRC
  have hSJ : S ⊆ J R := hJR ▸ subset_spanIn
  have hspan : Desingularization.LogRegularModels.spanIn R' S = Desingularization.LogRegularModels.spanIn R' {j} := by
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn le_rfl (fun s hs => hJ (hSJ hs))
    · refine spanIn_subset_spanIn le_rfl ?_
      rintro _ rfl
      exact spanIn_subset_spanIn hRR'.1 subset_spanIn (hJR ▸ hj)
  obtain ⟨t, htS, ht0, ht⟩ := hb.gen_of_princ hloc hj0 hspan
  have hjt : Desingularization.LogRegularModels.spanIn R' {j} = Desingularization.LogRegularModels.spanIn R' {t} := hspan.symm.trans ht
  have hut : Desingularization.LogRegularModels.IsUnitIn R' (j / t) := isUnit_div_of_spanIn_singleton_eq hj0 ht0 hjt
  have hCR : C ≤ R := ((hb.spec_iff).1 hRC).2.1
  have hSt : ∀ s ∈ S, s / t ∈ R' := fun s hs =>
    (mem_spanIn_singleton_iff_div_mem ht0).1 (ht ▸ (subset_spanIn hs : s ∈ Desingularization.LogRegularModels.spanIn R' S))
  have hSN : ∀ s ∈ S, s / t ∈ normalizedBlowupChart C S t := fun s hs =>
    le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))
  have hCN : C ≤ normalizedBlowupChart C S t := fun x hx => le_normalize _ (Algebra.subset_adjoin (Or.inl hx))
  have hNc : Desingularization.LogRegularModels.IsAffineChart (normalizedBlowupChart C S t) := (hn.blc_chart hC hSf).1
  have hNR' : normalizedBlowupChart C S t ≤ R' := by
    refine normalize_le_of_isNormal hb (Algebra.adjoin_le ?_) hnorm
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hRR'.1 (hCR hx)
    · exact hSt s hs
  obtain ⟨Q, ⟨hQN, hdomQ⟩, -⟩ := hb.centre hloc hNR'
  have hQpt : IsPoint Q := ⟨_, hNc, hQN⟩
  obtain ⟨-, hQnorm, -⟩ := hb.pt hQpt
  have hNQ : normalizedBlowupChart C S t ≤ Q := ((hb.spec_iff).1 hQN).2.1
  have hRQ : R ≤ Q := by
    intro y hy
    obtain ⟨a, ha, b, hbC, hbu, rfl⟩ := ((hb.spec_iff).1 hRC).2.2 y hy
    have hbQ : Desingularization.LogRegularModels.IsUnitIn Q b := isUnit_of_dominates_of_mem hdomQ (hNQ (hCN hbC)) (isUnit_of_dominates hRR' hbu)
    rw [div_eq_mul_inv]
    exact Q.mul_mem (hNQ (hCN ha)) hbQ.2.2
  have hsQ : ∀ x ∈ J R, x / t ∈ Q := by
    intro x hx
    rw [hJR] at hx
    have : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn Q {t} :=
      spanIn_subset_spanIn hRQ (fun s hs => (mem_spanIn_singleton_iff_div_mem ht0).2 (hNQ (hSN s hs)))
    exact (mem_spanIn_singleton_iff_div_mem ht0).1 (this hx)
  have hjtQ : Desingularization.LogRegularModels.IsUnitIn Q (j / t) := isUnit_of_dominates_of_mem hdomQ (hsQ j hj) hut
  have hJQ : ∀ x ∈ J R, x / j ∈ Q := by
    intro x hx
    have e : x / j = x / t * (j / t)⁻¹ := by field_simp
    rw [e]
    exact Q.mul_mem (hsQ x hx) hjtQ.2.2
  have hTQ' := hTQ Q hRQ hQnorm hdomQ hJQ
  have h1 : R' ∈ Desingularization.LogRegularModels.spec Q := hb.mid hT hTQ' hdomQ.1
  have h2 : R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart C S t) := hb.trans hQN h1
  exact ((hn.charts hW hCW hS).2 ⟨t, htS, ht0, h2⟩).1

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedBlowupDomination
