import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StratumMaximalIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StratumUnitCriterion
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryValuations
universe u

section
variable (k : Type u) [Field k]

theorem eq_of_isStratum_of_components_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hNoFreeParams : LogCharts.NoFreeParamsAtMonomialPoint k) (hKr : KrullProperty k) (hFP : FaceRadicalIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      components V (pullback X π₀) η = components V (pullback X π₀) η' → η = η' := by
  intro K _ _ X π₀ V hGS R hR η hηV η' hη'V hRη hRη' hst hst' hcomps
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := id hGS
  have hVo : IsOpenIn V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (localizationAway A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : spec (localizationAway A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : localizationAway A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQR : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ R := fun b hb => (hMonomialsMemMono K (pullback X π₀) R hPtR hπR C b hb).1.1
  have hchar : ∀ ζ ∈ V, R ≤ ζ → IsStratum (pullback X π₀) ζ → ∀ R' ∈ spec R,
      (∀ b ∈ C.Q, ¬ IsUnitIn ζ (LogCharts.laurentMonomial C.e b) → ¬ IsUnitIn R' (LogCharts.laurentMonomial C.e b)) → R' ≤ ζ := by
    intro ζ hζV hRζ hstζ R' hR' hR'P
    let Fz : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {b | b ∈ C.Q ∧ IsUnitIn ζ (LogCharts.laurentMonomial C.e b)}
        add_mem' := by
          rintro b1 b2 ⟨h1, u1⟩ ⟨h2, u2⟩
          exact ⟨C.Q.add_mem h1 h2, by rw [laurentMonomial_add]; exact isUnitIn_mul u1 u2⟩
        zero_mem' := ⟨C.Q.zero_mem, by rw [laurentMonomial_zero]; exact isUnitIn_one ζ⟩ }
    have hFz : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ Fz → b ∈ Fz := by
      rintro b hb b' hb' ⟨-, hU⟩
      rw [laurentMonomial_add] at hU
      exact ⟨hb, isUnitIn_of_mul_left (hRζ (hQR b hb)) (hRζ (hQR b' hb')) hU⟩
    obtain ⟨ηF, hηFR, hFchar⟩ := hFP K (pullback X π₀) R hPtR C Fz (fun b hb => hb.1) hFz
    have hζR : ζ ∈ spec R := (hV.gen hVv hR).mpr ⟨hζV, hRζ⟩
    have hζηF : ζ ≤ ηF := (hFchar ζ hζR).mp (fun b hb hbF hU => hbF ⟨hb, hU⟩)
    have hR'ηF : R' ≤ ηF := (hFchar R' hR').mp (fun b hb hbF hU => hR'P b hb (fun h => hbF ⟨hb, h⟩) hU)
    have hηFζ : ηF ≤ ζ := le_of_isStratum_of_not_isUnitIn_laurentMonomial hB hV hCG hMonomialDivEqUnitMulMonomial hVv hL hA'V hζV (le_trans hA'R hRζ) hstζ
      (hB.mid hηFR hRζ hζηF) (fun b hb h => (hFchar ηF hηFR).mpr le_rfl b hb (fun hF => h hF.2))
    exact le_trans hR'ηF hηFζ
  have key : ∀ ζ ∈ V, ∀ ζ' ∈ V, R ≤ ζ → R ≤ ζ' → IsStratum (pullback X π₀) ζ' →
      components V (pullback X π₀) ζ = components V (pullback X π₀) ζ' → ζ ≤ ζ' := by
    intro ζ hζV ζ' hζ'V hRζ hRζ' hstζ' hc
    apply hchar ζ' hζ'V hRζ' hstζ' ζ ((hV.gen hVv hR).mpr ⟨hζV, hRζ⟩)
    intro b hb hb' hbU
    have hbM : LogCharts.laurentMonomial C.e b ∈ monomials (pullback X π₀) ζ' :=
      mem_monomials_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hζ'V hRζ' (hMonomialsMemMono K (pullback X π₀) R hPtR hπR C b hb).1
    obtain ⟨ξ, hξc, hξU⟩ := exists_mem_components_not_isUnitIn hB hV hI hMonomialsMemMono hNoFreeParams hKr hGS hζ'V hbM hb'
    rw [← hc] at hξc
    exact hξU (isUnitIn_of_le hξc.2.1 hbU)
  exact le_antisymm (key η hηV η' hη'V hRη hRη' hst' hcomps) (key η' hη'V η hηV hRη' hRη hst hcomps.symm)

theorem exists_face_stratum_of_mem_monomials (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hCF : LogCharts.LogChartFaceIsUnitFace k) (hFP : FaceRadicalIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∃ η ∈ V, R ≤ η ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η m ∧
      ∀ ξ ∈ components V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0) :=
  exists_stratum_isUnitIn_le_iff_ord_eq_zero k hB hV hI hGC hCG hMonomialDivEqUnitMulMonomial hMonomialsMemMono hCF hFP

theorem stratum_eq_of_components_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hNoFreeParams : LogCharts.NoFreeParamsAtMonomialPoint k) (hKr : KrullProperty k) (hFP : FaceRadicalIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      components V (pullback X π₀) η = components V (pullback X π₀) η' → η = η' :=
  eq_of_isStratum_of_components_eq k hB hV hI hGC hCG hMonomialDivEqUnitMulMonomial hMonomialsMemMono hNoFreeParams hKr hFP

theorem strata_pullback_finite_of_isGoodOver (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
      (strata V (pullback X π₀)).Finite :=
  strata_finite k hB hV hI hGC hCG hMonomialDivEqUnitMulMonomial
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
