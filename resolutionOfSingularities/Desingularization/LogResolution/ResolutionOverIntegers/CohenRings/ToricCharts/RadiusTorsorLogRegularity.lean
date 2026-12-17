import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RadiusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ChartAxiomsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorToroidal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (SubalgebraToricChart ExistsToricChartOfPrincipal ToricChartBaseChange ToricChartIsLogRegular RadiusTorsorIsLogRegular)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorChart
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ} {ph : Λ →+* Λ}

theorem nonempty_logCoordinates_radiusTorsorChart_of_boundary (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {A R : Subalgebra Λ K} (hRA : R ∈ spec A)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {g : K} (hpu : ¬ IsUnit (p : Λ)) (hgR : g ∈ R) (hpg : (p : K) ∈ spanIn R {g})
    (htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {g}) (C : LogCoordinates R (spanIn R {g})) (hgn : ¬ IsUnitIn R g)
    {m₁ m₂ : K} (hm₁ : m₁ ∈ R) (hm₁0 : m₁ ≠ 0) (hm₁g : spanIn R {g} ⊆ radicalIn R {m₁})
    (hm₂ : m₂ ∈ R) (hm₂0 : m₂ ≠ 0) (hm₂g : spanIn R {g} ⊆ radicalIn R {m₂}) {r : ℕ} (hr : 0 < r)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] {T : K'}
    (htr : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤) {R' : Subalgebra Λ K'}
    (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hdom : Dominates (comapBase R') R) :
    Nonempty (LogCoordinates R' (spanIn R' {algebraMap K K' g})) := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  have : FaithfulSMul Λ K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have hT0 : T ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  set Tu : K'ˣ := Units.mk0 T hT0 with hTu
  obtain ⟨A₁, α, u₁, v, A', hRA₁, ⟨Tc⟩, huU, hgu, rfl, -, ⟨T'⟩, hR'A'⟩ := exists_toricChart_radiusTorsorChart_at_boundaryPoint hW hE hToricBaseChange hRA hA hpu hgR hpg htg C
    hgn hm₁ hm₁0 hm₁g hm₂ hm₂0 hm₂g hr Tu rfl htr hadj hR' hdom
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  have hαR : unitMonomial C.e α ∈ R := hloc₁.1 (Tc.emem α Tc.αint.1)
  have hαn : ¬ IsUnitIn R (unitMonomial C.e α) := fun hU => hgn (by rw [hgu]; exact LogRegularLocus.isUnitIn_mul huU hU)
  have hA'R' := (hB.spec_iff.1 hR'A').2.1
  have hmαR' : algebraMap K K' (unitMonomial C.e α) ∈ R' :=
    hA'R' (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (Tc.emem α Tc.αint.1))))
  have hnon : unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0) ∈ nonUnitsIn R' := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
    refine ⟨hmαR', fun hU => ?_⟩
    have hd : IsUnitIn (comapBase R') (unitMonomial C.e α) := ⟨hmαR', unitMonomial_ne_zero C.e α, by
      show algebraMap K K' (unitMonomial C.e α)⁻¹ ∈ R'; rw [map_inv₀]; exact hU.2.2⟩
    exact (hdom.2 ⟨hαR, hαn⟩).2 hd
  obtain ⟨C'', -⟩ := hG p κ red ee mt sb t ph hW K' (fun _ => ({unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0)} : Set K')) _
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v)) (cubeMonomials C.e Tu) (Fin.append α 0) hpu T' (fun _ _ => rfl) R' hR'A' hnon
  have hx : unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0) = algebraMap K K' (unitMonomial C.e α) := by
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

theorem radiusTorsorIsLogRegular_of_normalizedBlowupProperties (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hK : KrullDomainProperty Λ) (hVr : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ) (hToricBaseChange : ToricChartBaseChange Λ) : RadiusTorsorIsLogRegular Λ t := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  intro K _ _ _ j F hBoundaryContainsParameters W V' N D r hH K' _ _ _ _ T hT hTK hgoodV R' hR'
  have : FaithfulSMul Λ K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨A, m₁, m₂, hToricData, hR'A⟩ := id hR'
  have hRA : comapBase R' ∈ spec A := radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty Λ hB hK K j F W V' N D r hH K' T hT hTK R' hR' A m₁ m₂ hToricData hR'A
  set R := comapBase (K := K) R' with hRdef
  have hRV : R ∈ V' := hToricData.2.2.1 hRA
  obtain ⟨hWm, hV'W, hV'ne, -, hr, -, -, -, -, -, hMono⟩ := hH
  obtain ⟨J, ⟨hJ, -, -⟩, hWeq⟩ := hWm
  have hWv : IsNormalVariety W := by rw [hWeq]; exact (hN.var F.var hJ).1
  have hV'v : IsNormalVariety V' := hVr.openVar K V' W hWv hV'W hV'ne
  have hOver : LiesOver V' F.X := fun R₁ hR₁ => by
    have h := hV'W.1 hR₁
    rw [hWeq] at h
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := h
    exact ⟨R₂, hR₂, hd⟩
  obtain ⟨⟨C0⟩, g, hg⟩ := hgoodV R hRV
  have C : LogCoordinates R (spanIn R {g}) := hg ▸ C0
  have hgR : g ∈ R := by
    have h1 : g ∈ pullback F.X F.π R := by
      rw [hg]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, (one_mul g).symm⟩
    refine ToricExtensionRegularity.spanIn_subset_self ?_ h1
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact hd.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.idealSheaf_subset_of_isCoherentIdeal F.var F.idl hR₀ hf)
  have hpe : F.p = p := ToricChartStructure.eq_of_prime_of_not_isUnit_natCast hW F.p_prime F.p_nonunit
  have hpu : ¬ IsUnit (p : Λ) := hpe ▸ F.p_nonunit
  have hpg : (p : K) ∈ spanIn R {g} := by
    rw [← hg, ← hpe]
    obtain ⟨R₀, hR₀, hd₀⟩ := hOver R hRV
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, F.pπ R₀ hR₀⟩
  have htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {g} := by
    intro i
    rw [← hg]
    obtain ⟨R₀, hR₀, hd₀⟩ := hOver R hRV
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, hBoundaryContainsParameters R₀ hR₀ i⟩
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨⟨n₁, hn₁, hN₁⟩, ⟨n₂, hn₂, hD₂⟩⟩ := hMono R hRV
  obtain ⟨hNm, hDm⟩ := hToricData.2.2.2.2.2.2.2 R hRA
  have key : ∀ {m n : K}, m ∈ A → n ∈ boundaryMonoid (pullback F.X F.π) R → spanIn R {m} = spanIn R {n} →
      m ≠ 0 ∧ spanIn R {g} ⊆ radicalIn R {m} := by
    intro m n hmA hn hmn
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · have : n ∈ spanIn R {m} := by
        rw [hmn]; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul n).symm⟩
      obtain ⟨c, -, hc⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
      exact hn.2.1 (by rw [hc, h0, mul_zero])
    · rw [← hg] at hx
      have := hn.2.2 hx
      unfold radicalIn at this ⊢; rw [hmn]; exact this
  obtain ⟨hm₁0, hm₁g⟩ := key hToricData.2.2.2.1 hn₁ (hNm.symm.trans hN₁)
  obtain ⟨hm₂0, hm₂g⟩ := key hToricData.2.2.2.2.1 hn₂ (hDm.symm.trans hD₂)
  have hdom : Dominates (comapBase R') R := ⟨le_rfl, fun _ h => h⟩
  have hLC : Nonempty (LogCoordinates R' (spanIn R' {algebraMap K K' g})) := by
    by_cases hgU : IsUnitIn R g
    · exact nonempty_logCoordinates_radiusTorsorChart_of_dominates Λ hB hRA hToricData.1 C hgU (hAR hToricData.2.2.2.1) hm₁g (hAR hToricData.2.2.2.2.1) hm₂g hr hT hTK hR'A hdom
    · exact nonempty_logCoordinates_radiusTorsorChart_of_boundary hW hE hG hToricBaseChange hRA hToricData.1 hpu hgR hpg htg C hgU (hAR hToricData.2.2.2.1) hm₁0 hm₁g
        (hAR hToricData.2.2.2.2.1) hm₂0 hm₂g hr hT hTK hR'A hdom
  have hπV : IsCoherentIdeal V' (pullback F.X F.π) := (hI.pull_idl F.var (LocalToricChart.isOpenSubspace_self hVr hV'v) hOver F.idl).1
  obtain ⟨S, -, hSA, -, hS⟩ := hπV A hToricData.1 hToricData.2.2.1
  have hupA : mapToExtensionField (K' := K') A ≤ R' := Subalgebra.map_le.2 hAR
  have hpu' := ExtensionFieldIdeal.pullToExtension_eq_spanIn_image hB hVr hV'v hToricData.2.2.1 hS (hB.spec_iff.1 hR'A).1 hupA
  have hSg : spanIn R S = spanIn R {g} := (hS R hRA).symm.trans hg
  have hRR' : ∀ x ∈ R, algebraMap K K' x ∈ R' := fun x hx => hx
  have heq : pullToExtension V' (pullback F.X F.π) R' = spanIn R' {algebraMap K K' g} := by
    rw [hpu']
    apply Set.Subset.antisymm
    · have := spanIn_image_subset_of_subset hRR' (S := S) (S' := {g}) hSg.le
      rwa [Set.image_singleton] at this
    · have := spanIn_image_subset_of_subset hRR' (S := {g}) (S' := S) hSg.ge
      rwa [Set.image_singleton] at this
  unfold IsLogRegular; rw [heq]; exact hLC

theorem radiusTorsorIsLogRegular_of_normalizationFinite (hNF : NormalizationFinite Λ) (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ)
    (hToricBaseChange : ToricChartBaseChange Λ) : RadiusTorsorIsLogRegular Λ t :=
  radiusTorsorIsLogRegular_of_normalizedBlowupProperties hW (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.krullDomainProperty_of_frobeniusLiftBase hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hW)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupProperties_of_frobeniusLiftBase hNF hW) hE hG hToricBaseChange

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
