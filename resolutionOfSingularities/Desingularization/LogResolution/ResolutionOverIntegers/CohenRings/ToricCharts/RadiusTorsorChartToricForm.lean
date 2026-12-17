import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RadiusTorsorLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CubeChartToricForm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
  Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CubeMonomialCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorChart
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ} {ph : Λ →+* Λ}

theorem radiusTorsorChartIsLocalToricFormAtBoundary_of_toricChart (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hM : ToricChartMonomialProperties Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.RadiusTorsorChartIsLocalToricFormAtBoundary Λ t := by
  intro K _ _ _ A R hRA hA g q hq hqu hgR hpg htg hC hgn m₁ m₂ hm₁ hm₁0 hm₁g hm₂ hm₂0 hm₂g r hr K' _ _ _ _ T htr hadj
    R' hR' hdom πR hπR π' hπ'
  obtain rfl := ToricChartStructure.eq_of_prime_of_not_isUnit_natCast hW hq hqu
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  have : FaithfulSMul Λ K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨C⟩ := hC
  have hLC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.nonempty_logCoordinates_radiusTorsorChart_of_boundary hW hE hG hToricBaseChange hRA hA hqu hgR hpg htg C hgn hm₁ hm₁0 hm₁g hm₂ hm₂0 hm₂g hr
    htr hadj hR' hdom
  have hT0 : T ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  set Tu : K'ˣ := Units.mk0 T hT0 with hTu
  have hTuv : (Tu : K') = T := rfl
  obtain ⟨A₁, α, u₁, v, A', hRA₁, ⟨Tc⟩, huU, hgu, hA'def, hA'ch, ⟨T'⟩, hR'A'⟩ := exists_toricChart_radiusTorsorChart_at_boundaryPoint hW hE hToricBaseChange hRA hA hqu hgR hpg
    htg C hgn hm₁ hm₁0 hm₁g hm₂ hm₂0 hm₂g hr Tu rfl htr hadj hR' hdom
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  refine ⟨hLC, ⟨A', hA'ch, hR'A'⟩, ?_⟩
  have hle : R.map (IsScalarTower.toAlgHom Λ K K') ≤ R' := by
    rintro _ ⟨x, hx, rfl⟩; exact hdom.1 hx
  have hx : unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0) = algebraMap K K' (unitMonomial C.e α) := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
  have huR' : IsUnitIn R' (algebraMap K K' u₁) := ⟨hdom.1 huU.1, by simpa using huU.2.1, by
    rw [← map_inv₀]; exact hdom.1 huU.2.2⟩
  have hπ'' : π' R' = spanIn R' {unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0)} := by
    rw [hπ', hx]
    exact spanIn_singleton_eq_of_eq_unit_mul huR' ((congrArg (algebraMap K K') hgu).trans (map_mul _ _ _))
  have hA₁B : mapToExtensionField (K' := K') A₁ ≤ R.map (IsScalarTower.toAlgHom Λ K K') := Subalgebra.map_mono hloc₁.1
  have hloc2 := CubeMonomialCharts.isLocalToricForm_of_subalgebraToricChart hW hM hqu T' hA'def hA₁B hR'A' hπ''
  have hsp : spanIn R {g} = spanIn R {unitMonomial C.e α} :=
    spanIn_singleton_eq_of_eq_unit_mul huU hgu
  have hπα : πR R = spanIn R {unitMonomial C.e α} := hπR.trans hsp
  have hsplit0 := exists_isUnitIn_mul_laurentMonomial_of_unit (fun q hq => C.mem q hq) C.gen Tc.αint hπα (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.isLocalToricForm_self πR R)
  refine isLocalToricFormTrans Λ K' (fun S => (S : Set K')) π' _ _ R' _ _ hle (fun x hx => isUnitIn_of_le hle hx)
    (isLocalToricForm_self_of_eq_top _ _) ?_ hloc2
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨u, χ, hu, hχ, he⟩ := hsplit0 _ ⟨j, rfl⟩
    refine ⟨IsScalarTower.toAlgHom Λ K K' u, IsScalarTower.toAlgHom Λ K K' χ,
      ⟨⟨u, hu.1, rfl⟩, by simpa using hu.2.1, ⟨u⁻¹, hu.2.2, by simp⟩⟩,
      mem_laurentMonomials_of_subset Set.subset_union_left (map_mem_laurentMonomials (IsScalarTower.toAlgHom Λ K K').toRingHom hχ), ?_⟩
    have : ((cubeMonomials C.e Tu (Fin.castAdd 1 j) : K'ˣ) : K') = algebraMap K K' (C.e j) := by
      simp [cubeMonomials, Fin.append_left]
    simp only [this, he, map_mul]
    rfl
  · refine ⟨1, T, isUnitIn_one _, mem_laurentMonomials_of_mem_closure (Submonoid.subset_closure (Or.inr rfl)), ?_⟩
    have : ((cubeMonomials C.e Tu (Fin.natAdd C.r j) : K'ˣ) : K') = T := by
      simp [cubeMonomials, Fin.append_right, hTuv]
    simp only [this, one_mul]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
