import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FrobeniusSurjectiveModP
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsorSupplement
section
universe u

section

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {j : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j) (F₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K₂ (j + 1))
variable (stab : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K → Prop) (eqv : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K → Prop) (eqv₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K₂ → Prop)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet {n n' : ℕ} (hn : n = n') (E : Fin n → MvPowerSeries (Fin n') (WittVector p O)) :
    WittVector p O :=
  Matrix.det (Matrix.of fun i k : Fin n => MvPowerSeries.coeff (Finsupp.single (Fin.cast hn k) 1) (E i))

end

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsorSupplement
