import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.LogChartAlgebra.AdjoinMonomialsFG
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

namespace AdjoinMonomials
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem isGeneratedByPthPowersAndMonomials_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) {Q Q' : AddSubmonoid (Fin r → ℤ)} (y : Fin c → K)
    (W : Fin d → K) (hQQ' : Q ≤ Q') (hG : IsGeneratedByPthPowersAndMonomials A e Q y W) : IsGeneratedByPthPowersAndMonomials (adjoinMonomials A e Q') e Q' y W := by
  have hAS : (A : Set K) ⊆ Subring.closure ({x | ∃ a ∈ adjoinMonomials A e Q', x = a ^ ringExpChar K} ∪
      {f | ∃ a ∈ Q', f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W) := by
    intro x hx
    refine Subring.closure_mono ?_ (hG hx)
    rintro z (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | hy) | hW)
    · exact Or.inl (Or.inl (Or.inl ⟨a, le_adjoinMonomials A e Q' ha, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨a, hQQ' ha, rfl⟩))
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hW
  intro x hx
  have h1 : x ∈ Subring.closure (Set.range (algebraMap k K) ∪ ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) := by
    rw [← Algebra.adjoin_eq_ring_closure]; exact hx
  refine (Subring.closure_le.2 ?_) h1
  rintro z (⟨c, rfl⟩ | hzA | ⟨a, ha, rfl⟩)
  · exact hAS (A.algebraMap_mem c)
  · exact hAS hzA
  · exact Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))

theorem generatesField_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (hA : GeneratesField A) :
    GeneratesField (adjoinMonomials A e Q') := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hA x
  exact ⟨a, le_adjoinMonomials A e Q' ha, b, le_adjoinMonomials A e Q' hb, hb0, hx⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := hR
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

end AdjoinMonomials
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.AdjoinMonomials

theorem logChartRingAdjoinSaturated_of_localizationAxioms (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) (hCG : WeakLogChartRingPointsGood k)
    (hNG : GoodPointIsNormalOfFG k) : LogChartRingAdjoinSaturated k := by
  intro K _ _ π π' A r c d e Q Q' y W a₀ hLC hQQ' hQ'fg hsat' hrad
  show IsNormal (adjoinMonomials A e Q') ∧ IsLogChartRing π' (adjoinMonomials A e Q') e Q' y W a₀
  obtain ⟨hchart, -, -, hQ, ⟨hPA, hG⟩, hpd, ha₀, hord, -⟩ := hLC
  have hFG : (adjoinMonomials A e Q').FG := adjoinMonomials_fg A e Q' hchart.1 hQ'fg
  have hFrac : GeneratesField (adjoinMonomials A e Q') := generatesField_adjoinMonomials A e Q' hchart.2.1
  have hP' : monomialSubalgebra (k := k) e Q' y W ≤ adjoinMonomials A e Q' := monomialSubalgebra_le_adjoinMonomials A e y W hPA
  have hG' : IsGeneratedByPthPowersAndMonomials (adjoinMonomials A e Q') e Q' y W := isGeneratedByPthPowersAndMonomials_adjoinMonomials A e y W hQQ' hG
  have hord' := exists_nsmul_sub_mem_of_le hQ hQQ' hord
  have hQ' := closure_eq_top_of_le hQ hQQ'
  have hNF : IsWeakLogChartRing π' (adjoinMonomials A e Q') e Q' y W a₀ :=
    ⟨⟨hFG, hFrac⟩, hQ'fg, hsat', hQ', ⟨hP', hG'⟩, hpd, hQQ' ha₀, hord', hrad⟩
  have hnorm : IsNormal (adjoinMonomials A e Q') := by
    intro x hx
    refine hB.mem_local.2 fun R hR => ?_
    exact hNG K π' (adjoinMonomials A e Q') R hFG hFrac hR (hCG K π' (adjoinMonomials A e Q') r c d e Q' y W a₀ hNF R hR) x
      (isIntegral_of_le (le_of_mem_spec hR) hx)
  exact ⟨hnorm, ⟨hFG, hFrac, hnorm⟩, hQ'fg, hsat', hQ', ⟨hP', hG'⟩, hpd, hQQ' ha₀, hord', hrad⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
