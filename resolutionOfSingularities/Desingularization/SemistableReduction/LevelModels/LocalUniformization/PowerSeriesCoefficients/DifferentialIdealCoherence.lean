import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DifferentialIdealLowDegree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K]

theorem lowDegreeCoeffs_finite {σ : Type} [Finite σ] (τ : K → MvPowerSeries σ K) {S : Set K} (hS : S.Finite) (n : ℕ) :
    (lowDegreeCoeffs τ S n).Finite := by
  refine ((hS.prod (Finsupp.finite_of_degree_le (σ := σ) n)).image
    fun x => coeff x.2 (τ x.1)).subset ?_
  rintro _ ⟨f, hf, d, hd, rfl⟩
  exact ⟨(f, d), ⟨hf, hd⟩, rfl⟩

theorem isCoherentIdealSheaf_diffIdeal (hB : BallPresentationProperties vk) (hK : CoeffPreservationProperties vk) (hBase : SpecLocalizationProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk)
    (hGC : LogCharts.LogChartNearGoodPoint vk) (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique vk) (hCG : LogCharts.PointsOfLogChartGood vk) (hTP : LogCharts.TaylorMapExistsUnique vk)
    (hTC : LogCharts.TaylorMapsDifferByReparam vk) (hI : IdealSheafProperties vk)
    {π J : IdealSheaf vk K} {W V : ModelSpace vk K} (n : ℕ) (hVW : IsOpenSubspace V W) (hπW : IsCoherentIdealSheaf W π) (hJW : IsCoherentIdealSheaf W J)
    (hV : ∀ R ∈ V, π R ⊆ R ∧ HasLogCoordinates π R) : IsCoherentIdealSheaf V (taylorCoeffIdeal π J n) := by
  apply hI.loc
  intro R hR
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hVW.2 R hR
  obtain ⟨S, hSf, hSA, -, hSgen⟩ := hπW A₀ hA₀ (hA₀V.trans hVW.1)
  obtain ⟨C⟩ := (hV R hR).2
  obtain ⟨s, hsA, hsU, a₀, hlog⟩ := hGC K π A₀ R hA₀ hRA₀ ⟨S, hSf, hSA, hSgen⟩ C
  have hs0 : s ≠ 0 := hsU.2.1
  obtain ⟨hAc, hspec⟩ := hBase.away_chart hA₀ hsA hs0
  set A := away A₀ s
  have hAV : spec A ⊆ V := by
    rw [hspec]
    exact fun x hx => hA₀V hx.1
  have hRA : R ∈ spec A := by
    rw [hspec]
    exact ⟨hRA₀, hsU⟩
  obtain ⟨SJ, hSJf, hSJA, ⟨f₀, hf₀, hf₀0⟩, hSJgen⟩ := hJW A hAc (hAV.trans hVW.1)
  obtain ⟨τ, hτ, hτA⟩ := (hLogChartTaylorExistsUnique K π A C.r C.c C.d C.e C.monoid C.y C.W a₀ hlog).1 1
  have hτA' : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f) := hτA A.one_mem
  refine ⟨A, lowDegreeCoeffs τ SJ n, hAc, hRA, lowDegreeCoeffs_finite τ hSJf n, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, d, hd, rfl⟩
    exact hτA' f (hSJA hf) d
  · intro R' hR'
    have hpt' : IsPoint R' := ⟨A, hAc, hR'⟩
    obtain ⟨hπ', ⟨C''⟩⟩ := hV R' (hAV hR')
    obtain ⟨C', φ, -, -, -, -, -, -, hrep⟩ := hCG K π A C.r C.c C.d C.e C.monoid C.y C.W a₀ hlog R' hR'
    obtain ⟨τ', hτ'm, hτ't, -⟩ := (hTP K π R' hpt' C').1 1
    obtain ⟨cc, hcc, hsub⟩ := hrep τ τ' hτ (isTaylorInCoordinates_of_isTaylor C' τ' hτ'm hτ't)
    obtain ⟨hccN, e, hdet⟩ := hcc
    obtain ⟨cc', hcc'N, hinv⟩ := hPowerSeriesExtension.inv (R := R') cc e.symm hccN hdet
    have hsub' : ∀ f, τ' f = subst cc' (τ f) := fun f => by rw [hsub f, hinv]
    have hlocA : IsLocalizationOf A R' := (hBase.spec_iff.mp hR').2
    have hτR' : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τ f) :=
      hK.kloc τ hτ.1 (fun f hf => hτA' f hf) hlocA
    have hJR' : J R' = span R' SJ := hSJgen R' hR'
    rw [diffIdeal_eq_span_lowDegreeCoeffs hTC hB hpt' hπ' C' τ' hτ'm hτ't]
    apply Set.Subset.antisymm
    · apply span_subset_of_subset_span
      intro x hx
      have h1 := lowDegreeCoeffs_subset_span_of_subst hB (R := R') τ' τ cc' hcc'N (fun f _ => hsub' f) hx
      refine span_subset_of_subset_span ?_ h1
      rw [hJR']
      exact lowDegreeCoeffs_span_subset τ hτR'
    · apply span_subset_of_subset_span
      intro x hx
      have h1 := lowDegreeCoeffs_subset_span_of_subst hB (R := R') τ τ' cc hccN (fun f _ => hsub f) hx
      refine span_mono ?_ h1
      rintro _ ⟨f, hf, d, hd, rfl⟩
      exact ⟨f, by rw [hJR']; exact mem_span_of_mem hf, d, hd, rfl⟩
  · exact ⟨f₀, ⟨f₀, hf₀, 0, by simp, by rw [coeff_zero_eq_constantCoeff_apply, hτ.1]⟩, hf₀0⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
