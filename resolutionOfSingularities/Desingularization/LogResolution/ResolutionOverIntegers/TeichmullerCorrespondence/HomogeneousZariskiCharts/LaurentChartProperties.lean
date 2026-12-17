import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SpanNonUnitsIn
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.StrictNormalCrossingsPolynomialExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {r : ℕ}

theorem isStrictNormalCrossingsPrincipal_pullToExtension [IsNoetherianRing Λ] [FaithfulSMul Λ K] [FaithfulSMul Λ K'] (hb : ChartAxioms Λ) (hv : VarietyProperties Λ)
    {B : Subalgebra Λ K} (hBc : IsNormalAffineChart B) (z : Fin r → K') (hz : AlgebraicIndependent K z) (J : IdealSheaf Λ K)
    (hJ : ∀ R ∈ spec B, IsStrictNormalCrossingsPrincipal J R) {R' : Subalgebra Λ K'} (hR' : R' ∈ spec (laurentChart B z)) :
    IsStrictNormalCrossingsPrincipal (pullToExtension (spec B) J) R' := by
  have hR₀ := comapBase_mem_spec hb B z hz hR'
  have hLR' : laurentChart B z ≤ R' := le_of_mem_spec hR'
  have hR₀loc : IsLocalSubalgebra (comapBase (K := K) R') := isLocalSubalgebra_comapBase (hb.spec_iff.1 hR').1
  obtain ⟨⟨C, hC⟩, hprin⟩ := hJ _ hR₀
  have hBR₀ : B ≤ comapBase (K := K) R' := fun b hb' => hLR' (algebraMap_mem_laurentChart z hb')
  have h1 : laurentChart B z ≤ laurentChart (comapBase (K := K) R') z := laurentChart_mono hBR₀ z
  have hW : ∀ b ∈ comapBase (K := K) R', algebraMap K K' b ∈ R' := fun b hb' => hb'
  have h2 : laurentChart (comapBase (K := K) R') z ≤ R' :=
    laurentChart_le hW (fun i => hLR' (mem_laurentChart B z i)) (fun i => hLR' (inv_mem_laurentChart B z i))
  have hmidL : R' ∈ spec (laurentChart (comapBase (K := K) R') z) := hb.mid hR' h1 h2
  have hpoly := mem_spec_adjoinCoords_of_mem_spec_laurentChart hb z hz hmidL
  obtain ⟨hs, hg⟩ := RegularSystemExtension.sncPrincipalOfPolynomialExtension Λ K K' r z (comapBase (K := K) R') (J (comapBase (K := K) R')) hz
    ⟨B, hBc, hR₀⟩ ⟨C, hC⟩ hprin R' hpoly (dominates_refl _)
  have heq : pullToExtension (spec B) J R' = spanIn R' (algebraMap K K' '' J (comapBase (K := K) R')) := by
    unfold pullToExtension; rw [setOf_exists_dominates_mem_eq hv (hv.spec_var hBc) hR₀ hR₀loc J]
  exact ExistsTorsorWithMonomialBoundaryNoetherian.isStrictNormalCrossingsPrincipal_congr (J := fun R'' => spanIn R'' (algebraMap K K' '' J (comapBase (K := K) R'))) heq.symm
    ⟨hs, hg⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem laurentChartProperties (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : LaurentChartProperties Λ := by
  have hb := chartAxioms_of_isNoetherianRing Λ
  have hv : VarietyProperties Λ := varietyProperties_of_gradingProperties Λ hb (gradingProperties_of_chartAxioms Λ hb)
  intro K _ _ _ K' _ _ _ _ _ r z B hz hzt hBc
  exact ⟨LaurentChartPoints.isNormalAffineChart_laurentChart hb hBc z hz hzt, fun R' h => LaurentChartPoints.comapBase_mem_spec hb B z hz h,
    fun R h => LaurentChartPoints.exists_comapBase_eq hb B z hz h, fun J hJ R' h => LaurentChartPoints.isStrictNormalCrossingsPrincipal_pullToExtension hb hv hBc z hz J hJ h⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
