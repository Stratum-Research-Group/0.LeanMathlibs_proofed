import Desingularization.FunctorialResolution.AscentAlongSmoothMaps.PrincipalityAscends
import Desingularization.FunctorialResolution.GoodSetups.Definitions
namespace Desingularization.FunctorialResolution.GoodSetups.PolynomialBaseSmoothness
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.polyBase_map_of_smooth : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodPolynomialBaseSmoothPullback.{u} := by
  intro k _ _ A B _ _ _ _ _ _ _ _ f hf r 𝔞 𝔟 IS I 𝔡 d hP
  letI : Algebra A B := (f : A →+* B).toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  haveI : Algebra.Smooth A B := RingHom.smooth_algebraMap.1 hf
  exact _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.baseData_map_algebraMap k A B 𝔟 𝔞 IS I 𝔡 d hP

end

end Desingularization.FunctorialResolution.GoodSetups.PolynomialBaseSmoothness
