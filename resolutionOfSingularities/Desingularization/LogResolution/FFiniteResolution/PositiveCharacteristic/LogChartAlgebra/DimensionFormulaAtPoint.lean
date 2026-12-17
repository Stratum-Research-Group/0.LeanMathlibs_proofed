import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace ResidueFieldTrdeg
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem trdeg_fractionRing_eq_of_isFractionRing (A : Subalgebra k K) [IsFractionRing A K] :
    Algebra.trdeg k (FractionRing A) = Algebra.trdeg k K :=
  ((FractionRing.algEquiv A K).restrictScalars k).trdeg_eq

theorem trdeg_residueField_eq_trdeg_fractionRing_quotient (A R : Subalgebra k K) (h : A ≤ R) [IsLocalRing R] (p : Ideal A) [p.IsPrime]
    (hl : @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _) :
    Algebra.trdeg k (IsLocalRing.ResidueField R) = Algebra.trdeg k (FractionRing (A ⧸ p)) := by
  let _ : Algebra A R := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e1 : R ≃ₐ[k] Localization.AtPrime p :=
    (IsLocalization.algEquiv p.primeCompl R (Localization.AtPrime p)).restrictScalars k
  let e2 := IsLocalRing.ResidueField.mapAlgEquiv e1
  let e3 : FractionRing (A ⧸ p) ≃ₐ[k] p.ResidueField :=
    (FractionRing.algEquiv (A ⧸ p) p.ResidueField).restrictScalars k
  rw [e2.trdeg_eq, ← e3.trdeg_eq]

end ResidueFieldTrdeg

theorem dimensionFormulaAtPoint_of_dimensionFormula (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hD : DimensionFormula k) :
    DimensionFormulaAtPoint k := by
  intro K _ _ R _ n hR hn
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨_, hF, _, hFT⟩ := hB.chart hA
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  obtain ⟨p, hp, -, -, hl⟩ := hB.atPrime hAR hRA
  obtain ⟨a, b, ha, hb, hs⟩ := hD A n (by rw [ResidueFieldTrdeg.trdeg_fractionRing_eq_of_isFractionRing A]; exact hn) p hp
  refine ⟨a, b, ?_, ?_, hs⟩
  · let _ : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R, ha]
    rfl
  · rw [ResidueFieldTrdeg.trdeg_residueField_eq_trdeg_fractionRing_quotient A R hAR p hl, hb]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
