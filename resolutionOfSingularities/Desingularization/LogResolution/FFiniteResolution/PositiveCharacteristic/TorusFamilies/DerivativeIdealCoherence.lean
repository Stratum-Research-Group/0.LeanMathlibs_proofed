import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DerivativeIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem isCoherentIdeal_derivativeIdeal (hB : BallTranslationProperties k) (hK : PreservationProperties k) (hBase : SubalgebraSpecProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k)
    (hGC : LogCharts.LogChartOnBasicOpen k) (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k)
    (hTC : LogCharts.TaylorMapsDifferByReparam k) (hI : IdealSheafProperties k)
    {π J : IdealSheaf k K} {W V : BirationalSpace k K} (n : ℕ) (hVW : IsOpenIn V W) (hπW : IsCoherentIdeal W π) (hJW : IsCoherentIdeal W J)
    (hV : ∀ R ∈ V, π R ⊆ R ∧ IsLogRegular π R) : IsCoherentIdeal V (taylorCoeffIdeal π J n) := by
  apply hI.loc
  intro R hR
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hVW.2 R hR
  obtain ⟨S, hSf, hSA, -, hSgen⟩ := hπW A₀ hA₀ (hA₀V.trans hVW.1)
  obtain ⟨C⟩ := (hV R hR).2
  obtain ⟨s, hsA, hsU, a₀, hlog⟩ := hGC K π A₀ R hA₀ hRA₀ ⟨S, hSf, hSA, hSgen⟩ C
  have hs0 : s ≠ 0 := hsU.2.1
  obtain ⟨hAc, hspec⟩ := hBase.away_chart hA₀ hsA hs0
  set A := localizationAway A₀ s
  have hAV : spec A ⊆ V := by rw [hspec]; exact fun x hx => hA₀V hx.1
  have hRA : R ∈ spec A := by rw [hspec]; exact ⟨hRA₀, hsU⟩
  obtain ⟨SJ, hSJf, hSJA, ⟨f₀, hf₀, hf₀0⟩, hSJgen⟩ := hJW A hAc (hAV.trans hVW.1)
  obtain ⟨τ, hτ, hτA⟩ := (hLogChartTaylorMapExistsUnique K π A C.r C.c C.d C.e C.Q C.y C.W a₀ hlog).1 1
  have hτA' : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f) := hτA A.one_mem
  refine ⟨A, lowDegreeSeriesCoeffs τ SJ n, hAc, hRA, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, d, hd, rfl⟩; exact hτA' f (hSJA hf) d
  · intro R' hR'
    have hpt' : IsPoint R' := ⟨A, hAc, hR'⟩
    obtain ⟨hπ', ⟨C''⟩⟩ := hV R' (hAV hR')
    obtain ⟨C', φ, -, -, -, -, hrep⟩ := hCG K π A C.r C.c C.d C.e C.Q C.y C.W a₀ hlog R' hR'
    obtain ⟨τ', hτ'm, hτ't, -⟩ := (hTP K π R' hpt' C').1 1
    obtain ⟨cc, hcc, hsub⟩ := hrep τ τ' hτ (isChartTaylor_of_isLogTaylorTranslation C' τ' hτ'm hτ't)
    obtain ⟨hccN, e, hdet⟩ := hcc
    obtain ⟨cc', hcc'N, hinv⟩ := hPowerSeriesHomExtensionLaws.inv (R := R') cc e.symm hccN hdet
    have hsub' : ∀ f, τ' f = subst cc' (τ f) := fun f => by rw [hsub f, hinv]
    have hlocA : IsLocalizationOf A R' := (hBase.spec_iff.mp hR').2
    have hτR' : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τ f) :=
      hK.kloc τ hτ.1 (fun f hf => hτA' f hf) hlocA
    have hJR' : J R' = spanIn R' SJ := hSJgen R' hR'
    rw [derivativeIdeal_eq_spanIn_lowDegreeSeriesCoeffs hTC hB hpt' hπ' C' τ' hτ'm hτ't]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset_spanIn
      intro x hx
      have h1 := lowDegreeSeriesCoeffs_subset_spanIn_of_subst hB (R := R') τ' τ cc' hcc'N (fun f _ => hsub' f) hx
      refine spanIn_subset_of_subset_spanIn ?_ h1
      rw [hJR']
      exact lowDegreeSeriesCoeffs_spanIn_subset τ hτR'
    · apply spanIn_subset_of_subset_spanIn
      intro x hx
      have h1 := lowDegreeSeriesCoeffs_subset_spanIn_of_subst hB (R := R') τ τ' cc hccN (fun f _ => hsub f) hx
      refine spanIn_mono ?_ h1
      rintro _ ⟨f, hf, d, hd, rfl⟩
      exact ⟨f, by rw [hJR']; exact subset_spanIn hf, d, hd, rfl⟩
  · exact ⟨f₀, ⟨f₀, hf₀, 0, by simp, by rw [coeff_zero_eq_constantCoeff_apply, hτ.1]⟩, hf₀0⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
