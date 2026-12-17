import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormClosureStrictTransform
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace FiberResidueMap
variable {Λ : Type u} [CommRing Λ]

theorem isOpenSubspace_of_subset {K : Type u} [Field K] [Algebra Λ K] {U V W : PointSpace Λ K}
    (h1 : IsOpenSubspace U V) (h2 : V ⊆ W) : IsOpenSubspace U W :=
  ⟨h1.1.trans h2, h1.2⟩

theorem fiberResidueMap_eq_compositeResidueMap {D : DivisorData Λ} (P : DivisorPoint D) : P.fiberResidueMap = compositeResidueMap P.ξη P.ρ P.ρX := rfl

theorem fiberResidueMap_apply {D : DivisorData Λ} (P : DivisorPoint D) (x : P.ξ) :
    P.fiberResidueMap x = P.ρX ⟨P.ρ ⟨(x : D.Hp.K), P.ξη x.2⟩, ⟨⟨(x : D.Hp.K), P.ξη x.2⟩, x.2, rfl⟩⟩ := rfl

theorem isUnitIn_one {K : Type u} [Field K] [Algebra Λ K] (R : Subalgebra Λ K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem isUnitIn_mono {K : Type u} [Field K] [Algebra Λ K] {R S : Subalgebra Λ K} (h : R ≤ S) {f : K}
    (hf : IsUnitIn R f) : IsUnitIn S f := ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isUnitIn_neg {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {f : K}
    (hf : IsUnitIn R f) : IsUnitIn R (-f) :=
  ⟨R.neg_mem hf.1, neg_ne_zero.mpr hf.2.1, by rw [inv_neg]; exact R.neg_mem hf.2.2⟩

end FiberResidueMap
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
