import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CubeSubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ChartAxiomsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogCoordinatesUnit
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (SubalgebraToricChart ExistsToricChartOfPrincipal ToricChartBaseChange ToricChartIsLogRegular ToricExtensionLocalChartIsLogRegular LogRegularOfCube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CubeMonomialCharts
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ} {ph : Λ →+* Λ}

theorem nonempty_logCoordinates_of_mem_spec_toricExtension (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {R : Subalgebra Λ K} {g : K} {c₀ : ℕ}
    (hpu : ¬ IsUnit (p : Λ)) (hpt : IsChartPoint R) (hgR : g ∈ R) (hpg : (p : K) ∈ spanIn R {g})
    (htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {g}) (C : LogCoordinates R (spanIn R {g})) (hgn : ¬ IsUnitIn R g)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] {μ : K'}
    (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {R' : Subalgebra Λ K'}
    (hR' : R' ∈ spec (toricExtensionLocalChart R g c₀ μ)) (hdom : Dominates (comapBase R') R) :
    Nonempty (LogCoordinates R' (spanIn R' {algebraMap K K' g})) := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  have : FaithfulSMul Λ K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨A₁, hA₁, hRA₁, α, ⟨T⟩, hsp⟩ := exists_subalgebraToricChart_span_eq_unitMonomial hW hE hpu hpt hgR hpg htg C hgn
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  have hαR : unitMonomial C.e α ∈ R := hloc₁.1 (T.emem α T.αint.1)
  obtain ⟨u₁, hu₁, hgu⟩ : ∃ u₁ ∈ R, g = u₁ * unitMonomial C.e α := by
    have : g ∈ spanIn R {g} := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul g).symm⟩
    rw [hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  obtain ⟨u₂, hu₂, hαu⟩ : ∃ u₂ ∈ R, unitMonomial C.e α = u₂ * g := by
    have : unitMonomial C.e α ∈ spanIn R {unitMonomial C.e α} :=
      (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul _).symm⟩
    rw [← hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  have hg0 : g ≠ 0 := by
    intro h0; exact unitMonomial_ne_zero C.e α (by rw [hαu, h0, mul_zero])
  have hu12 : u₁ * u₂ = 1 := by
    have : g = (u₁ * u₂) * g := by rw [mul_assoc, ← hαu, ← hgu]
    exact mul_right_cancel₀ hg0 (this.symm.trans (one_mul g).symm)
  have huU : IsUnitIn R u₁ := ⟨hu₁, left_ne_zero_of_mul_eq_one hu12,
    by rw [inv_eq_of_mul_eq_one_right hu12]; exact hu₂⟩
  have hαn : ¬ IsUnitIn R (unitMonomial C.e α) := fun hU => hgn (by rw [hgu]; exact LogRegularLocus.isUnitIn_mul huU hU)
  have hμ0 : μ ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  set μu : K'ˣ := Units.mk0 μ hμ0 with hμu
  obtain ⟨A', rfl, -, ⟨T'⟩, hR'A'⟩ := exists_adjoin_unitMonomial_cube_subalgebraToricChart hW hToricBaseChange hpu hA₁ T hRA₁ huU hgu μu rfl htr hadj hR'
  have hA'R' := (hB.spec_iff.1 hR'A').2.1
  have hmαR' : algebraMap K K' (unitMonomial C.e α) ∈ R' :=
    hA'R' (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (T.emem α T.αint.1))))
  have hnon : unitMonomial (cubeMonomials C.e μu) (Fin.append α 0) ∈ nonUnitsIn R' := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
    refine ⟨hmαR', fun hU => ?_⟩
    have hd : IsUnitIn (comapBase R') (unitMonomial C.e α) := ⟨hmαR', unitMonomial_ne_zero C.e α, by
      show algebraMap K K' (unitMonomial C.e α)⁻¹ ∈ R'; rw [map_inv₀]; exact hU.2.2⟩
    exact (hdom.2 ⟨hαR, hαn⟩).2 hd
  obtain ⟨C'', -⟩ := hG p κ red ee mt sb t ph hW K' (fun _ => ({unitMonomial (cubeMonomials C.e μu) (Fin.append α 0)} : Set K')) _
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (cubeMonoid C.Q α c₀)) (cubeMonomials C.e μu) (Fin.append α 0) hpu T' (fun _ _ => rfl) R' hR'A' hnon
  have hx : unitMonomial (cubeMonomials C.e μu) (Fin.append α 0) = algebraMap K K' (unitMonomial C.e α) := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
  rw [hx] at C''
  have huR' : IsUnitIn R' (algebraMap K K' u₁) := ⟨hdom.1 huU.1, by simpa using huU.2.1, by
    rw [← map_inv₀]; exact hdom.1 huU.2.2⟩
  have hspan : spanIn R' {algebraMap K K' g} = spanIn R' {algebraMap K K' (unitMonomial C.e α)} := by
    have e1 : algebraMap K K' g = algebraMap K K' u₁ * algebraMap K K' (unitMonomial C.e α) :=
      (congrArg (algebraMap K K') hgu).trans (map_mul _ _ _)
    have e2 : algebraMap K K' (unitMonomial C.e α) = (algebraMap K K' u₁)⁻¹ * algebraMap K K' g := by
      rw [e1, ← mul_assoc, inv_mul_cancel₀ huR'.2.1, one_mul]
    unfold spanIn; congr 1
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, e1]
      exact Submodule.smul_mem _ (⟨_, huR'.1⟩ : R') (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, e2]
      exact Submodule.smul_mem _ (⟨_, huR'.2.2⟩ : R') (Submodule.subset_span rfl)
  have hrad : radicalIn R' {algebraMap K K' (unitMonomial C.e α)} = radicalIn R' (spanIn R' {algebraMap K K' g}) := by
    unfold radicalIn; rw [spanIn_spanIn, hspan]
  exact ⟨SncPrincipalization.logCoordOfRadicalEq (Set.singleton_subset_iff.2 hmαR') hrad C''⟩

theorem toricExtensionLocalChartIsLogRegular_of_toricChart (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ)
    (hToricBaseChange : ToricChartBaseChange Λ) : ToricExtensionLocalChartIsLogRegular Λ t := by
  intro K _ _ _ R g c₀ q hq hqu hpt hgR hpg htg _ hC K' _ _ _ _ μ htr hadj R' hR' hdom
  obtain rfl := ToricChartStructure.eq_of_prime_of_not_isUnit_natCast hW hq hqu
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  obtain ⟨C⟩ := hC
  by_cases hgU : IsUnitIn R g
  · exact nonempty_logCoordinates_of_isUnitIn Λ hB hpt hgR C hgU htr hadj hR' hdom
  · exact nonempty_logCoordinates_of_mem_spec_toricExtension hW hE hG hToricBaseChange hqu hpt hgR hpg htg C hgU htr hadj hR' hdom

theorem logRegularOfCube_of_gradingProperties (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hGr : GradingProperties Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ) (hToricBaseChange : ToricChartBaseChange Λ) : LogRegularOfCube Λ t := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  intro K _ _ _ j F hBoundaryContainsParameters c₀ hc₀ K' _ _ _ _ μ hμ hgen J hJ R hR hgood hprin R' hR' hdom
  obtain ⟨g, hg⟩ := hprin
  obtain ⟨hpt, hspec, hπ'⟩ := toricExtensionBlowupPointMemChart Λ hB hGr hV hI hN K j F c₀ hc₀ K' μ hμ hgen J hJ R hR g hg R' hR' hdom
  have hgR : g ∈ R := by
    have h1 : g ∈ pullback F.X F.π R := by
      rw [hg]; exact mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, (one_mul g).symm⟩
    refine ToricExtensionRegularity.spanIn_subset_self ?_ h1
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact hd.1 (idealSheaf_subset_of_isCoherentIdeal F.var F.idl hR₀ hf)
  have hpg : (F.p : K) ∈ spanIn R {g} := by
    rw [← hg]
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hR
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, F.pπ R₀ hR₀⟩
  have htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {g} := by
    intro i
    rw [← hg]
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hR
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, hBoundaryContainsParameters R₀ hR₀ i⟩
  have h1 : Nonempty (LogCoordinates R (spanIn R {g})) := by
    have := hgood; unfold IsLogRegular at this; rwa [hg] at this
  have h2 := toricExtensionLocalChartIsLogRegular_of_toricChart hW hE hG hToricBaseChange K R g c₀ F.p F.p_prime F.p_nonunit hpt hgR hpg htg hc₀ h1 K' μ hμ hgen
    R' hspec hdom
  unfold IsLogRegular; rw [hπ']; exact h2

theorem logRegularOfCube_of_normalizationFinite (hNF : NormalizationFinite Λ) (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ)
    (hToricBaseChange : ToricChartBaseChange Λ) : LogRegularOfCube Λ t :=
  logRegularOfCube_of_gradingProperties hW (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.gradingProperties_of_frobeniusLiftBase hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hW)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupProperties_of_frobeniusLiftBase hNF hW) hE hG hToricBaseChange

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
