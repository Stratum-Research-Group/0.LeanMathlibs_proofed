import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupGoodness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FinitenessOfStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood (ExistsToricChartAtPoint ExistsFacePrime IsLogRegularOfLogBlowupPoint)
universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart hiding isUnitIn_div isUnitIn_inv isUnitIn_mono isUnitIn_mul isUnitIn_one isUnitIn_pow isUnitIn_zpow
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates
variable (k : Type u) [CommRing k] {mt : ℕ} {t : Fin mt → k}

theorem eq_of_isStratum_of_components_eq (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : ExistsToricChartAtPoint k t)
    (hKr : KrullDomainProperty k) (hFP : ExistsFacePrime k t) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      components V (pullback X π₀) η = components V (pullback X π₀) η' → η = η' := by
  intro K _ _ _ X π₀ V hGS htX R hR η hηV η' hη'V hRη hRη' hst hst' hcomps
  obtain ⟨hX, hπ₀, hVv, hOv, hgood, hpX, hPS⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, hL⟩ := exists_away_isToricChart hGC hGS htX hA hRA hAV ⟨S, hSf, hSA, hS⟩ hR C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : spec (away A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : away A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsChartPoint R := ⟨A, hA, hRA⟩
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQR : ∀ b ∈ C.Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ R := fun b hb => (monomial_mem_boundaryMonoid hπR C hb).1.1
  have hchar : ∀ ζ ∈ V, R ≤ ζ → IsStratum (pullback X π₀) ζ → ∀ R' ∈ spec R,
      (∀ b ∈ C.Q, ¬ IsUnitIn ζ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) → ¬ IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)) → R' ≤ ζ := by
    intro ζ hζV hRζ hstζ R' hR' hR'P
    let Fz : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {b | b ∈ C.Q ∧ IsUnitIn ζ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)}
        add_mem' := by
          rintro b1 b2 ⟨h1, u1⟩ ⟨h2, u2⟩
          exact ⟨C.Q.add_mem h1 h2, by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_add]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_mul u1 u2⟩
        zero_mem' := ⟨C.Q.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_zero]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_one ζ⟩ }
    have hFz : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ Fz → b ∈ Fz := by
      rintro b hb b' hb' ⟨-, hU⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_add] at hU
      exact ⟨hb, isUnitIn_of_mul_left (hRζ (hQR b hb)) (hRζ (hQR b' hb')) hU⟩
    obtain ⟨ηF, hηFR, -, hFchar⟩ := exists_prime_of_face hI hV hFP hGS htX hR C Fz (fun b hb => hb.1) hFz
    have hζR : ζ ∈ spec R := (hV.gen hVv hR).mpr ⟨hζV, hRζ⟩
    have hζηF : ζ ≤ ηF := (hFchar ζ hζR).mp (fun b hb hbF hU => hbF ⟨hb, hU⟩)
    have hR'ηF : R' ≤ ηF := (hFchar R' hR').mp (fun b hb hbF hU => hR'P b hb (fun h => hbF ⟨hb, h⟩) hU)
    have hηFζ : ηF ≤ ζ := le_of_isStratum_of_not_isUnitIn_monomial hB hV hVv hL hA'V hζV (le_trans hA'R hRζ) hstζ
      (hB.mid hηFR hRζ hζηF) (fun b hb h => (hFchar ηF hηFR).mpr le_rfl b hb (fun hF => h hF.2))
    exact le_trans hR'ηF hηFζ
  have key : ∀ ζ ∈ V, ∀ ζ' ∈ V, R ≤ ζ → R ≤ ζ' → IsStratum (pullback X π₀) ζ' →
      components V (pullback X π₀) ζ = components V (pullback X π₀) ζ' → ζ ≤ ζ' := by
    intro ζ hζV ζ' hζ'V hRζ hRζ' hstζ' hc
    apply hchar ζ' hζ'V hRζ' hstζ' ζ ((hV.gen hVv hR).mpr ⟨hζV, hRζ⟩)
    intro b hb hb' hbU
    have hbM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ boundaryMonoid (pullback X π₀) ζ' :=
      mem_boundaryMonoid_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hζ'V hRζ' (monomial_mem_boundaryMonoid hπR C hb).1
    obtain ⟨ξ, hξc, hξU⟩ := exists_mem_components_not_isUnitIn hB hV hI hKr hGS hζ'V hbM hb'
    rw [← hc] at hξc
    exact hξU (isUnitIn_of_le hξc.2.1 hbU)
  exact le_antisymm (key η hηV η' hη'V hRη hRη' hst' hcomps) (key η' hη'V η hηV hRη' hRη hst hcomps.symm)

theorem localToricStructure_face (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : ExistsToricChartAtPoint k t)
    (hFP : ExistsFacePrime k t) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ m ∈ boundaryMonoid (pullback X π₀) R, ∃ η ∈ V, R ≤ η ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η m ∧
      ∀ ξ ∈ components V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0) :=
  exists_isStratum_isUnitIn_of_mem_boundaryMonoid k hB hV hI hGC hFP

theorem localToricStructure_stratum_unique (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : ExistsToricChartAtPoint k t)
    (hKr : KrullDomainProperty k) (hFP : ExistsFacePrime k t) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      components V (pullback X π₀) η = components V (pullback X π₀) η' → η = η' :=
  eq_of_isStratum_of_components_eq k hB hV hI hGC hKr hFP

theorem localToricStructure_strata_finite (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : ExistsToricChartAtPoint k t)
    :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) →
      (strata V (pullback X π₀)).Finite :=
  strata_finite_of_isGoodLogSetting k hB hV hI hGC
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata
