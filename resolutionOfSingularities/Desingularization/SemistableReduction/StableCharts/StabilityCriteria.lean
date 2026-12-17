import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ApproximableAppend
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement Desingularization.SemistableReduction.FormalFlows.GaussVariableChart Desingularization.SemistableReduction.FormalFlows.ApproximableElements

namespace ApproximableElements
theorem isApproximable_div {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {L : IntermediateField k Ω} {y x : Ω} (hy : IsApproximable w L y) (hx : x ∈ L) : IsApproximable w L (y / x) := by
  rw [div_eq_mul_inv]
  exact isApproximable_mul hy (isApproximable_of_mem (inv_mem hx))
end ApproximableElements

theorem stabilityCriteriaHold_of_valuation_algebraMap_eq_one {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : StabilityCriteriaHold k Ω := by
  have hN := Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw
  have hL := chartHenselizationClosed_of_chartsIntegrallyClosed hw hN
  have hP := primitiveHenselRootExists_of_chartsIntegrallyClosed hw hN
  have hProd : ExistsGaussProductChart k Ω (normValuation Ω) :=
    existsGaussProductChart (Charts.TrivialOnBase.chartExtendsTranscendentalResidue_of_isTrivialOnBase hw) (Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw) (Charts.TrivialOnBase.residueTranscendentalOrHasMinpoly_of_isTrivialOnBase hw)
  have hc1 : ∀ (K : IntermediateField k Ω) (C : MonomialChart (normValuation Ω) K) (N : ℕ) (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω),
      IsGaussTuple (normValuation Ω) K.val a 1 → (∀ z, normValuation Ω (g z) = normValuation Ω z) → (∀ i, g (a i) = a i) →
      (IsStableInHenselization C a g ↔ StableAt C a g) := by
    intro K C N a g hGa hg hga
    obtain ⟨D, hD, -⟩ := hProd K C N a hGa
    obtain ⟨H⟩ := nonempty_henselizationSubalgebra hL D hD
    simp only [IsStableInHenselization, productChartRing, localHenselization_centerSubalgebra]
    constructor
    · rintro ⟨h1, h3⟩
      exact stableAt_of_henselizationSubalgebra C H g hg hga (fun f hf => H.mem_subalgebra_iff.2 (h1 f hf).1)
        (fun f hf => H.mem_subalgebra_iff.2 (h1 f hf).2) (fun i => H.mem_subalgebra_iff.2 (h3 i))
    · rintro ⟨hS, h3⟩
      refine ⟨fun f hf => ⟨?_, ?_⟩, h3⟩
      · rw [← hS]
        exact ⟨f, mem_localHenselization_of_mem ((le_sup_left : C.R ≤ C.R ⊔ _) hf), rfl⟩
      · have : f ∈ g '' localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
          rw [hS]
          exact mem_localHenselization_of_mem ((le_sup_left : C.R ≤ C.R ⊔ _) hf)
        obtain ⟨y, hy, rfl⟩ := this
        rwa [g.symm_apply_apply]
  intro K C N a g hGa hgn hga
  have hg : ∀ z, normValuation Ω (g z) = normValuation Ω z := fun z => Subtype.ext (hgn z)
  have h1 := hc1 K C N a g hGa hg hga
  refine ⟨h1, fun C' hT hS => ?_, fun M c g' hN hGac hK => ?_⟩
  · obtain ⟨hSt, -⟩ := h1.1 hS
    obtain ⟨D, hD, -⟩ := hProd K C N a hGa
    obtain ⟨H⟩ := nonempty_henselizationSubalgebra hL D hD
    obtain ⟨D', hD', -⟩ := hProd K C' N a hGa
    obtain ⟨H'⟩ := nonempty_henselizationSubalgebra hL D' hD'
    simp only [IsStableInHenselization, productChartRing, localHenselization_centerSubalgebra] at hS ⊢
    obtain ⟨hs1, hs3⟩ := hS
    have hsub : localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) ⊆ (H'.S : Set Ω) := by
      rw [H'.coe]
      exact localHenselization_mono (sup_le_sup_right hT.1.localRing_le _)
    obtain ⟨hA, hA'⟩ := map_mem_of_isToricRefinement hT H' g hg (fun f hf => hsub (hs1 f hf).1) (fun i => hsub (hs3 i))
    have h3s : ∀ i, g.symm (C.x i) / C.x i ∈ H'.S := by
      intro i
      have hu1 : normValuation Ω (g (C.x i) / C.x i) = 1 := by
        rw [map_div₀, hg, div_self ((_root_.map_ne_zero _).2 (C.monomialCoordinates_ne_zero i))]
      have hui : (g (C.x i) / C.x i)⁻¹ ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) :=
        H.mem_subalgebra_iff.1 (H.inv _ (H.mem_subalgebra_iff.2 (hs3 i)) hu1)
      rw [← hSt] at hui
      obtain ⟨y, hy, hyeq⟩ := hui
      have : g.symm (C.x i) / C.x i = y := by
        apply g.injective
        rw [hyeq, map_div₀, g.apply_symm_apply, inv_div]
      rw [this]
      exact hsub hy
    obtain ⟨hB, -⟩ := map_mem_of_isToricRefinement hT H' g.symm (valuation_symm_apply hg) (fun f hf => hsub (hs1 f hf).2) h3s
    exact ⟨fun f hf => ⟨H'.mem_subalgebra_iff.1 (hA f hf), H'.mem_subalgebra_iff.1 (hB f hf)⟩,
      fun j => H'.mem_subalgebra_iff.1 (hA' j)⟩
  · have hrange : Set.range a ⊆ Set.range (Fin.append a c) := by
      rw [range_append]
      exact Set.subset_union_left
    have hmono : localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) ⊆
        localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range (Fin.append a c))) :=
      localHenselization_mono (sup_le_sup_left (Algebra.adjoin_mono hrange) _)
    have hkey := mem_localHenselization_of_mem_sup_adjoin_append_of_pos hw hP hProd C M N a c hN hGa hGac
    simp only [IsStableInHenselization, productChartRing, localHenselization_centerSubalgebra]
    constructor
    · rintro ⟨h1', h3'⟩
      refine ⟨fun f hf => ⟨?_, ?_⟩, fun i => ?_⟩
      · obtain ⟨he, -, hh, -⟩ := hK f (C.mem_field_of_mem_localRing hf)
        refine hkey _ ?_ hh.2
        rw [← he]
        exact (h1' f hf).1
      · obtain ⟨-, he', -, hh'⟩ := hK f (C.mem_field_of_mem_localRing hf)
        refine hkey _ ?_ hh'.2
        rw [← he']
        exact (h1' f hf).2
      · have hxK := C.mem_field_of_mem_localRing (C.x_mem i).1
        obtain ⟨he, -, hh, -⟩ := hK _ hxK
        refine hkey _ ?_ (isApproximable_div hh.2 ((le_sup_left : K ≤ K ⊔ _) hxK))
        rw [← he]
        exact h3' i
    · rintro ⟨h1', h3'⟩
      refine ⟨fun f hf => ?_, fun i => ?_⟩
      · obtain ⟨he, he', -, -⟩ := hK f (C.mem_field_of_mem_localRing hf)
        rw [he, he']
        exact ⟨hmono (h1' f hf).1, hmono (h1' f hf).2⟩
      · obtain ⟨he, -, -, -⟩ := hK _ (C.mem_field_of_mem_localRing (C.x_mem i).1)
        rw [he]
        exact hmono (h3' i)

end Desingularization.SemistableReduction.FormalFlows
