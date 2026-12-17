import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.BoundaryQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.HeightOnePrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.ResidueFieldQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.Strata

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.toric_strata_normal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricStrataNormal.{u} p := by
  intro K _ _ _ A r Q e α f' T _ hrad R hR P hP hht hfP
  obtain ⟨P0, hP0, rfl⟩ := hR
  have hαP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.boundary_monomial_mem_of_mem p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) f' (hrad _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0)) P hfP
  have hspan := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.height_one_prime_eq_span_monomials p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) P hht hαP
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.quotient_normal_of_boundary_prime p T P0 P hαP hspan).2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.Strata
