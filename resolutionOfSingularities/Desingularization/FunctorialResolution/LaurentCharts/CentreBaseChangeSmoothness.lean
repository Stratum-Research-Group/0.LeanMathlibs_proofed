import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.BaseChangeOfAdjoinedAlgebras
import Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.RegularParameters
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBaseChangeSmoothness
universe u

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.smoothAt_baseChangeChart : _root_.Desingularization.FunctorialResolution.LaurentCharts.SmoothBaseChangeSmoothAtPrimes.{u} := by
  intro k _ A A' _ _ _ _ _ _ r b hb φ hφ hk a R hfin hA B ψ hψ P _
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hs : ψ.Smooth := by
    by_cases ha : a = 0
    · subst ha
      refine _root_.Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.adjoin_baseChange_of_smooth (G := Fin r → ℤ) b hb φ hφ hk 1 one_ne_zero R hA _ ?_ ψ hψ
      have hB : (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') 0)⁻¹}) =
          Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') 1)⁻¹} := by
        have h0 : (algebraMap A' (FractionRing A') 0)⁻¹ ∈ Set.range (algebraMap A' (FractionRing A')) :=
          ⟨0, by rw [map_zero, inv_zero]⟩
        have h1 : (algebraMap A' (FractionRing A') 1)⁻¹ ∈ Set.range (algebraMap A' (FractionRing A')) :=
          ⟨1, by rw [map_one, inv_one]⟩
        rw [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h0),
          Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h1)]
      change Algebra.adjoin k (_ ∪ (fun c => AddMonoidAlgebra.single 0 c) ''
        (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') 0)⁻¹})) = _
      rw [hB]
    · exact _root_.Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.adjoin_baseChange_of_smooth (G := Fin r → ℤ) b hb φ hφ hk a ha R hA _ rfl ψ hψ
  exact _root_.Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.flat_and_regular_parameters_of_smooth ψ hs P

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBaseChangeSmoothness
