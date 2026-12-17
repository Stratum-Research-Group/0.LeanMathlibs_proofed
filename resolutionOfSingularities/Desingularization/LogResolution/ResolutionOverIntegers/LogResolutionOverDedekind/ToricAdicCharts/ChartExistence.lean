import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.LocalToricLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ChartExistenceCondition
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.EtaleToricChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.DivisorIdealFinitelyGenerated
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayUnitsMonotone
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.CenteredChartExistence

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LocalToricLift

set_option maxHeartbeats 1600000 in
theorem existsChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ExistsChart Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ π m D A R Sg _hpu hA hR hSg hgen hpπ htπ h1 hGood hDf hDv C
  haveI : IsNoetherianRing Λ := hB.noeth
  have hAR : A ≤ R := ((chartAxioms_of_isNoetherianRing Λ).spec_iff.1 hR).2.1
  have hπR : π R = spanIn R Sg := hgen.2 R hR
  have hsub : π R ⊆ R := hπR ▸ EtaleToricBoundary.spanIn_subset (fun x hx => hAR (hgen.1 hx))
  obtain ⟨g, hg⟩ := hGood.2
  have hgR : g ∈ R := hsub (hg ▸ Submodule.subset_span rfl)
  have hbsub : boundaryIdealWithDivisors π D R ⊆ radicalIn R {g} := by
    show spanIn R {f | ∃ a ∈ π R, ∃ b ∈ allDivisorsIdeal D R, f = a * b} ⊆ radicalIn R {g}
    apply spanIn_subset_radicalIn hgR
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [hg] at ha
    obtain ⟨r, rfl⟩ := mem_spanIn_singleton_iff.1 ha
    refine ⟨R.mul_mem (R.mul_mem r.2 hgR) hb.1, 1, ?_⟩
    rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨r * ⟨b, hb.1⟩, by push_cast; ring⟩
  obtain ⟨β, hβ, hβint, hβrad⟩ := C.bdry
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h0 : unitMonomial C.e β ∈ radicalIn R (boundaryIdealWithDivisors π D R) := by
      rw [hβrad]; exact mem_radicalIn_of_mem (Set.singleton_subset_iff.2 (C.mem β hβ)) rfl
    obtain ⟨-, n, hn⟩ := h0
    have hss : spanIn R (boundaryIdealWithDivisors π D R) = boundaryIdealWithDivisors π D R := by
      show spanIn R (spanIn R _) = spanIn R _
      exact spanIn_spanIn R _
    rw [hss] at hn
    obtain ⟨-, k, hk⟩ := hbsub hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hk
    rw [mul_zero, ← pow_mul] at hr
    exact pow_ne_zero _ (ToricChartExistence.unitMonomial_ne_zero C.e β) hr.symm
  obtain ⟨α, hα, v, hv, hgv⟩ := C.mono g hgR hg0 hbsub
  have hπα : π R = spanIn R {unitMonomial C.e α} := by rw [hg, hgv]; exact spanIn_singleton_unit_mul hv
  have heR : unitMonomial C.e α ∈ R := C.mem α hα
  have heNonU : unitMonomial C.e α ∈ nonUnitsIn R := by
    refine ⟨heR, fun hU => h1 ?_⟩
    rw [hπα, mem_spanIn_singleton_iff]
    exact ⟨⟨(unitMonomial C.e α)⁻¹, hU.2.2⟩, by
      show (unitMonomial C.e α)⁻¹ * unitMonomial C.e α = 1
      exact inv_mul_cancel₀ (ToricChartExistence.unitMonomial_ne_zero C.e α)⟩
  have hp : (p : K) ∈ spanIn R {unitMonomial C.e α} := hπα ▸ hpπ R hR
  have ht : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {unitMonomial C.e α} := fun i => hπα ▸ htπ R hR i
  obtain ⟨sb', hsb'A, hsb'R, hsb'B⟩ := exists_away_radicalIn_boundaryIdealWithDivisors_eq (divisorIdealFinitelyGenerated Λ) hA hR hSg hgen hDf hDv (C.mem β hβ) hβrad
  obtain ⟨u₁, hu₁A, hu₁R, -, -, hgpr, hsgen⟩ := exists_isUnitIn_away_of_radicalIn_eq hR hSg hgen.1 heR (IsPrincipalAt π R)
    (by rw [hπR.symm.trans hπα, radicalIn_spanIn_singleton]) (fun _ => hπR.symm.trans hπα)
  set u := u₁ * sb' with hudef
  have huA : u ∈ A := A.mul_mem hu₁A hsb'A
  have huR : IsUnitIn R u := isUnitIn_mul hu₁R hsb'R
  have hu0 : u ≠ 0 := huR.2.1
  have hu₁u : away A u₁ ≤ away A u := away_le_away_mul hsb'A hu0
  have hsb'u : away A sb' ≤ away A u := by
    rw [hudef, mul_comm]; exact away_le_away_mul hu₁A (by rw [mul_comm]; exact hu0)
  obtain ⟨hA1, hspec1⟩ := (chartAxioms_of_isNoetherianRing Λ).away_chart hA huA hu0
  have hR1 : R ∈ spec (away A u) := by rw [hspec1]; exact ⟨hR, huR⟩
  have hpA1 : (p : K) ∈ spanIn (away A u) {unitMonomial C.e α} := by
    rw [(chartAxioms_of_isNoetherianRing Λ).span_local]
    intro R' hR'
    have hle : away A u₁ ≤ R' := hu₁u.trans ((chartAxioms_of_isNoetherianRing Λ).spec_iff.1 hR').2.1
    rw [hspec1] at hR'
    have : (p : K) ∈ spanIn R' Sg := hgen.2 R' hR'.1 ▸ hpπ R' hR'.1
    exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 fun σ hσ => spanIn_mono_subalgebra hle ((hsgen σ hσ).2 hGood.2)) this
  obtain ⟨g1, hg1⟩ := mem_spanIn_singleton_iff.1 hpA1
  obtain ⟨s, hsA1, hsR, hem, c, y, hy, hyC, S, _, T0, hcc, ψ0, hψs, hψk, hψχ, hψy⟩ :=
    localToricLiftExists Λ p κ red ee m₀ sb t ph hB K (away A u) R (boundaryIdealWithDivisors π D R) hA1 hR1 C α hα heNonU hp ht
  have hs0 : s ≠ 0 := hsR.2.1
  obtain ⟨hA2, -⟩ := (chartAxioms_of_isNoetherianRing Λ).away_chart hA1 hsA1 hs0
  haveI : IsNoetherianRing (away (away A u) s) := ((chartAxioms_of_isNoetherianRing Λ).chart hA2).1
  have hA1A2 : away A u ≤ away (away A u) s := le_away _ _
  obtain ⟨T, -⟩ := exists_toricAdicChart_of_adicComplete_lift p (away (away A u) s) hα ⟨hβ, hβint⟩ hem y hy ⟨g1, hA1A2 g1.2⟩
    (Subtype.ext (by
      show ((p : ℕ) : K) = unitMonomial C.e α * (g1 : K)
      rw [mul_comm]; exact hg1.symm)) T0 hcc ψ0 hψs hψk hψχ hψy
  obtain ⟨n, hnA, hEq⟩ := exists_away_away_eq huA hsA1 hu0 hs0
  have hs'A : u * (u ^ n * s) ∈ A := A.mul_mem huA hnA
  have hs'R : IsUnitIn R (u * (u ^ n * s)) := isUnitIn_mul huR (isUnitIn_mul (isUnitIn_pow huR n) hsR)
  have hs'0 : u * (u ^ n * s) ≠ 0 := hs'R.2.1
  have key : ∀ A'' : Subalgebra Λ K, away (away A u) s = A'' → Nonempty (ToricAdicChart p A'' C.Q C.e α β) := by
    intro A'' h
    subst h
    exact ⟨T⟩
  have hus' : away A u ≤ away A (u * (u ^ n * s)) := hEq ▸ hA1A2
  refine ⟨_, hs'A, hs'R, α, β, key _ hEq, fun R' hR' => ⟨?_, ?_⟩, heNonU⟩
  · have hR'A : R' ∈ spec A ∧ IsUnitIn R' (u * (u ^ n * s)) := by
      have := ((chartAxioms_of_isNoetherianRing Λ).away_chart hA hs'A hs'0).2
      rw [this] at hR'
      exact hR'
    have hle : away A u₁ ≤ R' := (hu₁u.trans hus').trans ((chartAxioms_of_isNoetherianRing Λ).spec_iff.1 hR').2.1
    rw [hgen.2 R' hR'A.1]
    apply Set.Subset.antisymm
    · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 fun σ hσ => spanIn_mono_subalgebra hle ((hsgen σ hσ).2 hGood.2))
    · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (by
        rintro _ rfl; exact spanIn_mono_subalgebra hle (hgpr hGood.2)))
  · exact hsb'B R' (mem_spec_away_of_away_le hA hsb'A hsb'R.2.1 hs'A hs'0 (hsb'u.trans hus') hR')

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LocalToricLift
