import Desingularization.SemistableReduction.SeriesFamilies.TaylorCoefficientsLogTranslation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem isIdealSheaf_taylorCoeffIdeal (hB : LogChartBallPresentationProperties k) (hK : CoeffPreservationProperties k) (hBase : SubalgebraSpectrumProperties k) (hDeformationExtension : DeformationExtensionProperties k)
    (hGC : LogCharts.ExistsLogChartNearPoint k) (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k)
    (hTC : LogCharts.TaylorMapUniqueUpToReparametrization k) (hI : CoherentIdealProperties k)
    {π J : Desingularization.LogRegularModels.IdealSheaf k K} {W V : Desingularization.LogRegularModels.Model k K} (n : ℕ) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hπW : Desingularization.LogRegularModels.IsCoherentIdeal W π) (hJW : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (hV : ∀ R ∈ V, π R ⊆ R ∧ Desingularization.LogRegularModels.IsLogRegular π R) : Desingularization.LogRegularModels.IsCoherentIdeal V (taylorCoeffIdeal π J n) := by
  apply hI.loc
  intro R hR
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hVW.2 R hR
  obtain ⟨S, hSf, hSA, -, hSgen⟩ := hπW A₀ hA₀ (hA₀V.trans hVW.1)
  obtain ⟨C⟩ := (hV R hR).2
  obtain ⟨s, hsA, hsU, a₀, hlog⟩ := hGC K π A₀ R hA₀ hRA₀ ⟨S, hSf, hSA, hSgen⟩ C
  have hs0 : s ≠ 0 := hsU.2.1
  obtain ⟨hAc, hspec⟩ := hBase.away_chart hA₀ hsA hs0
  set A := away A₀ s
  have hAV : Desingularization.LogRegularModels.spec A ⊆ V := by rw [hspec]; exact fun x hx => hA₀V hx.1
  have hRA : R ∈ Desingularization.LogRegularModels.spec A := by rw [hspec]; exact ⟨hRA₀, hsU⟩
  obtain ⟨SJ, hSJf, hSJA, ⟨f₀, hf₀, hf₀0⟩, hSJgen⟩ := hJW A hAc (hAV.trans hVW.1)
  obtain ⟨τ, hτ, hτA⟩ := (hLogChartTaylorExistsUnique K π A C.r C.c C.d C.e C.Q C.y C.W a₀ hlog).1 1
  have hτA' : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f) := hτA A.one_mem
  refine ⟨A, lowDegreeCoeffs τ SJ n, hAc, hRA, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, d, hd, rfl⟩; exact hτA' f (hSJA hf) d
  · intro R' hR'
    have hpt' : IsPoint R' := ⟨A, hAc, hR'⟩
    obtain ⟨hπ', ⟨C''⟩⟩ := hV R' (hAV hR')
    obtain ⟨C', φ, -, -, -, -, hrep⟩ := hCG K π A C.r C.c C.d C.e C.Q C.y C.W a₀ hlog R' hR'
    obtain ⟨τ', hτ'm, hτ't, -⟩ := (hTP K π R' hpt' C').1 1
    obtain ⟨cc, hcc, hsub⟩ := hrep τ τ' hτ (isTaylorMap_of_isLogTranslation C' τ' hτ'm hτ't)
    obtain ⟨hccN, e, hdet⟩ := hcc
    obtain ⟨cc', hcc'N, hinv⟩ := hDeformationExtension.inv (R := R') cc e.symm hccN hdet
    have hsub' : ∀ f, τ' f = subst cc' (τ f) := fun f => by rw [hsub f, hinv]
    have hlocA : IsLocalizationOf A R' := (hBase.spec_iff.mp hR').2
    have hτR' : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τ f) :=
      hK.kloc τ hτ.1 (fun f hf => hτA' f hf) hlocA
    have hJR' : J R' = Desingularization.LogRegularModels.spanIn R' SJ := hSJgen R' hR'
    rw [taylorCoeffIdeal_eq_spanIn_lowDegreeCoeffs hTC hB hpt' hπ' C' τ' hτ'm hτ't]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset_spanIn
      intro x hx
      have h1 := lowDegreeCoeffs_subset_spanIn_of_subst hB (R := R') τ' τ cc' hcc'N (fun f _ => hsub' f) hx
      refine spanIn_subset_of_subset_spanIn ?_ h1
      rw [hJR']
      exact lowDegreeCoeffs_spanIn_subset τ hτR'
    · apply spanIn_subset_of_subset_spanIn
      intro x hx
      have h1 := lowDegreeCoeffs_subset_spanIn_of_subst hB (R := R') τ τ' cc hccN (fun f _ => hsub f) hx
      refine spanIn_mono ?_ h1
      rintro _ ⟨f, hf, d, hd, rfl⟩
      exact ⟨f, by rw [hJR']; exact mem_spanIn_of_mem hf, d, hd, rfl⟩
  · exact ⟨f₀, ⟨f₀, hf₀, 0, by simp, by rw [coeff_zero_eq_constantCoeff_apply, hτ.1]⟩, hf₀0⟩
end Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
