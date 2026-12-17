import Desingularization.SemistableReduction.LogChartAlgebra.NonunitsSpan
import Desingularization.SemistableReduction.LogChartAlgebra.StratumPointUnitMonomial
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.BoundaryComponents
universe u

section
variable (k : Type u) [Field k]

theorem stratumPoint_eq_of_components_eq (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hNoFreeParametersOnStratum : LogCharts.NoFreeParametersOnStratum k) (hKr : KrullProperty k) (hFP : RadicalOfFaceComplementIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η → IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η' →
      components V (Desingularization.LogRegularModels.pullback X π₀) η = components V (Desingularization.LogRegularModels.pullback X π₀) η' → η = η' := by
  intro K _ _ X π₀ V hGS R hR η hηV η' hη'V hRη hRη' hst hst' hcomps
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := id hGS
  have hVo : Desingularization.LogRegularModels.IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (Desingularization.LogRegularModels.pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ Desingularization.LogRegularModels.spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : Desingularization.LogRegularModels.spec (away A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : away A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : Desingularization.LogRegularModels.pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQR : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ R := fun b hb => (hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback X π₀) R hPtR hπR C b hb).1.1
  have hchar : ∀ ζ ∈ V, R ≤ ζ → IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) ζ → ∀ R' ∈ Desingularization.LogRegularModels.spec R,
      (∀ b ∈ C.Q, ¬ Desingularization.LogRegularModels.IsUnitIn ζ (LogCharts.laurentMonomial C.e b) → ¬ Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial C.e b)) → R' ≤ ζ := by
    intro ζ hζV hRζ hstζ R' hR' hR'P
    let Fz : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {b | b ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn ζ (LogCharts.laurentMonomial C.e b)}
        add_mem' := by
          rintro b1 b2 ⟨h1, u1⟩ ⟨h2, u2⟩
          exact ⟨C.Q.add_mem h1 h2, by rw [laurentMonomial_add]; exact isUnit_mul u1 u2⟩
        zero_mem' := ⟨C.Q.zero_mem, by rw [laurentMonomial_zero]; exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.BoundaryComponents.isUnit_one ζ⟩ }
    have hFz : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ Fz → b ∈ Fz := by
      rintro b hb b' hb' ⟨-, hU⟩
      rw [laurentMonomial_add] at hU
      exact ⟨hb, isU_left_of_isU_mul (hRζ (hQR b hb)) (hRζ (hQR b' hb')) hU⟩
    obtain ⟨ηF, hηFR, hFchar⟩ := hFP K (Desingularization.LogRegularModels.pullback X π₀) R hPtR C Fz (fun b hb => hb.1) hFz
    have hζR : ζ ∈ Desingularization.LogRegularModels.spec R := (hV.gen hVv hR).mpr ⟨hζV, hRζ⟩
    have hζηF : ζ ≤ ηF := (hFchar ζ hζR).mp (fun b hb hbF hU => hbF ⟨hb, hU⟩)
    have hR'ηF : R' ≤ ηF := (hFchar R' hR').mp (fun b hb hbF hU => hR'P b hb (fun h => hbF ⟨hb, h⟩) hU)
    have hηFζ : ηF ≤ ζ := le_of_not_isU_laurentMonomial hB hV hCG hMonomialDivUnitTimesMonomial hVv hL hA'V hζV (le_trans hA'R hRζ) hstζ
      (hB.mid hηFR hRζ hζηF) (fun b hb h => (hFchar ηF hηFR).mpr le_rfl b hb (fun hF => h hF.2))
    exact le_trans hR'ηF hηFζ
  have key : ∀ ζ ∈ V, ∀ ζ' ∈ V, R ≤ ζ → R ≤ ζ' → IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) ζ' →
      components V (Desingularization.LogRegularModels.pullback X π₀) ζ = components V (Desingularization.LogRegularModels.pullback X π₀) ζ' → ζ ≤ ζ' := by
    intro ζ hζV ζ' hζ'V hRζ hRζ' hstζ' hc
    apply hchar ζ' hζ'V hRζ' hstζ' ζ ((hV.gen hVv hR).mpr ⟨hζV, hRζ⟩)
    intro b hb hb' hbU
    have hbM : LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ζ' :=
      mem_mono_pull_of_le hB hV hI hX hπ₀ hVv hOv hR hζ'V hRζ' (hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback X π₀) R hPtR hπR C b hb).1
    obtain ⟨ξ, hξc, hξU⟩ := exists_mem_components_not_isU hB hV hI hMonoidMonomialsAreMonomial hNoFreeParametersOnStratum hKr hGS hζ'V hbM hb'
    rw [← hc] at hξc
    exact hξU (isU_of_le hξc.2.1 hbU)
  exact le_antisymm (key η hηV η' hη'V hRη hRη' hst' hcomps) (key η' hη'V η hηV hRη' hRη hst hcomps.symm)

theorem exists_stratumPoint_le_iff_ord_eq_zero (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hCF : LogCharts.LogChartFaceGeneralization k) (hFP : RadicalOfFaceComplementIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∃ η ∈ V, R ≤ η ∧ IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η ∧ Desingularization.LogRegularModels.IsUnitIn η m ∧
      ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, (η ≤ ξ ↔ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = 0) :=
  exists_stratumPoint_isU_monomial k hB hV hI hGC hCG hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial hCF hFP

theorem eq_of_isStratumPoint_of_components_eq (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hNoFreeParametersOnStratum : LogCharts.NoFreeParametersOnStratum k) (hKr : KrullProperty k) (hFP : RadicalOfFaceComplementIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η → IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η' →
      components V (Desingularization.LogRegularModels.pullback X π₀) η = components V (Desingularization.LogRegularModels.pullback X π₀) η' → η = η' :=
  stratumPoint_eq_of_components_eq k hB hV hI hGC hCG hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial hNoFreeParametersOnStratum hKr hFP

theorem strata_finite_of_isGoodModelOver (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
      (strata V (Desingularization.LogRegularModels.pullback X π₀)).Finite :=
  strata_finite k hB hV hI hGC hCG hMonomialDivUnitTimesMonomial
end
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
