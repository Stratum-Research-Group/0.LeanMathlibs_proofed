import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelBasic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousParts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace EquivariantBlowup
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem faithfulSMul_of_isScalarTower {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [FaithfulSMul k K] :
    FaithfulSMul k K' := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K K']
  exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective k K)

theorem dominates_of_isPrincipalAt_pullback [FaithfulSMul k K] (hV : VarietyProperties k) (hN : NormalizedBlowupCalculus k) (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    {t J : IdealSheaf k K} (ht : IsCoherentIdeal F.X t) (hti : F.G.IsHomogeneousIdeal F.X t) (hJ : IsCoherentIdeal F.X J) (hJi : F.G.IsHomogeneousIdeal F.X J)
    {R R₀ : Subalgebra k K} {w : LocalSeminorm k K} (hR : R ∈ normalizedBlowup F.X t) (hpr : IsPrincipalAt (pullback F.X J) R)
    (hR₀ : R₀ ∈ normalizedBlowup F.X J) (hc : w.IsCentredAt R) (hc₀ : w.IsCentredAt R₀) : Dominates R R₀ := by
  have hV1 := hN.isVariety_normalizedBlowup K j F F.X J F.var F.inv hJ hJi
  have hV2 := hN.isVariety_normalizedBlowup K j F F.X t F.var F.inv ht hti
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hV2.1 hR
  obtain ⟨RX, hRX, -, -, -, -, -, -, hd⟩ := hR
  have hov : LiesOver ({R} : PointSpace k K) (normalizedBlowup F.X J) := by
    refine (hN.over_iff (W' := {R}) F.var hJ ?_ ?_).1 ?_
    · intro R' h
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨A, hA, hRA⟩
    · intro R' h
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨RX, hRX, hd⟩
    · intro R' h
      rw [Set.mem_singleton_iff.1 h]
      exact hpr
  obtain ⟨R₁, hR₁, hd₁⟩ := hov R rfl
  have e : R₁ = R₀ := hP.cen_uniq hV1.1 hR₁ hR₀ (Domination.isCenteredAt_of_dominates hc hd₁) hc₀
  exact e ▸ hd₁

theorem isCoveredByHomogeneousCharts_setOf_isPrincipalAt [FaithfulSMul k K] (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {j : ℕ} {G : TorusGrading k K j}
    {W : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W) (hWi : G.IsCoveredByHomogeneousCharts W) (hJ : IsCoherentIdeal W J) (hJi : G.IsHomogeneousIdeal W J) :
    G.IsCoveredByHomogeneousCharts {R ∈ W | IsPrincipalAt J R} := by
  rintro R ⟨hRW, g₀, hg₀⟩
  obtain ⟨A, hA, hAi, hRA, hAW⟩ := hWi R hRW
  obtain ⟨S, hSf, ⟨hSA, hSgen⟩, hShom, hS0, hSne⟩ := hI.inv_fin hJ hJi hA hAi hAW
  have hL : IsLocalSubalgebra R := ModelProperties.isLocalSubalgebra_of_isNormalVariety hB hW hRW
  have hSR : spanIn R S = spanIn R {g₀} := (hSgen R hRA).symm.trans hg₀
  have hg₀0 : g₀ ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := hSne
    have hmem : f ∈ spanIn R {(0 : K)} := hSR ▸ (Submodule.subset_span hf : f ∈ Submodule.span R S)
    have h0 : f = 0 := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
      rw [← ha, smul_zero]
    exact hS0 f hf h0
  obtain ⟨g, hgS, hg0, hgen⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_generator_mem_of_spanIn_eq_singleton hL hg₀0 hSR
  set A' : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ ((· / g) '' S)) with hA'
  have hA'FG : A'.FG := by
    have e : A' = A ⊔ Algebra.adjoin k ((· / g) '' S) := by
      rw [hA', Algebra.adjoin_union, Algebra.adjoin_eq]
    rw [e]
    exact hA.1.sup (Subalgebra.fg_def.2 ⟨_, hSf.image _, rfl⟩)
  have hA'i : G.IsHomogeneous A' := by
    refine GradingProperties.isHomogeneous_adjoin_union G hAi ?_
    rintro f ⟨s, hs, rfl⟩
    obtain ⟨l, hl⟩ := hShom s hs
    obtain ⟨l', hl'⟩ := hShom g hgS
    exact ⟨l + -l', by show s / g ∈ _; rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hl')⟩
  have hdiv : ∀ R' : Subalgebra k K, spanIn R' S = spanIn R' {g} → ∀ s ∈ S, s / g ∈ R' := by
    intro R' h s hs
    have hmem : s ∈ spanIn R' {g} := h ▸ (Submodule.subset_span hs : s ∈ Submodule.span R' S)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
    have ha' : (a : K) * g = s := ha
    rw [← ha', mul_div_assoc, div_self hg0, mul_one]
    exact a.2
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hRY : R ∈ {R' ∈ spec A | A' ≤ R'} := by
    refine ⟨hRA, Algebra.adjoin_le ?_⟩
    rintro f (hf | ⟨s, hs, rfl⟩)
    · exact hAR hf
    · exact hdiv R hgen s hs
  have habove := hV.above (hV.spec_var hA) hA'FG
  have hspecInv : G.IsCoveredByHomogeneousCharts (spec A) := fun R' hR' => ⟨A, hA, hAi, hR', subset_rfl⟩
  obtain ⟨A'', hA'', hA''i, hRA'', hsub⟩ := habove.2 G hspecInv hA'i R hRY
  refine ⟨A'', hA'', hA''i, hRA'', fun R' hR' => ?_⟩
  obtain ⟨hR'A, hA'R'⟩ := hsub hR'
  refine ⟨hAW hR'A, g, ?_⟩
  rw [hSgen R' hR'A]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    refine Submodule.mem_span_singleton.2 ⟨⟨s / g, hA'R' (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))⟩, ?_⟩
    show (s / g) * g = s
    rw [div_mul_cancel₀ s hg0]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span hgS

end EquivariantBlowup

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
