import Foliation.AllRanks.Local.Slicing.LocalizeIndEtale
import Foliation.AllRanks.Local.Slicing.CompletionTransferStatements
import Foliation.AllRanks.Local.Slicing.SliceSaturation
import Foliation.AllRanks.Local.Slicing.SliceLocalIndEtale
import Foliation.AllRanks.Local.Slicing.SliceFoliationInvolutive

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} {EH : Type u} [Field EH] [Algebra k EH]
  (jH : P.chart.R →ₐ[k] EH)

theorem essFiniteType_sliceScaledNormalization (hP : P.IsAdmissible n ρ) : Algebra.EssFiniteType k (P.sliceScaledNormalization jH) :=
  haveI := scaledBoundaryNormalization_essFiniteType P hP
  Algebra.EssFiniteType.of_surjective (sharpSliceProjection P jH hP) (sharpSliceProjection_surjective P jH hP)

theorem exists_div_sliceScaledNormalization_of_mem_sliceField : ∀ x ∈ P.sliceField jH, ∃ a ∈ P.sliceScaledNormalization jH, ∃ b ∈ P.sliceScaledNormalization jH, b ≠ 0 ∧ x = a / b := by
  have : P.sliceField jH ≤ fractionIntermediateField (P.sliceScaledNormalization jH) := IntermediateField.adjoin_le_iff.2 fun z hz =>
    ⟨z, (mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing P jH hz).1, 1, one_mem _, one_ne_zero, by simp⟩
  exact fun x hx => this hx

theorem goodAtChartSlicePrimeOfSharp : GoodAtChartSlicePrimeOfSharp k Ω := by
  intro n ρ E _ _ D P hP EH _ _ jH hj cmp hc Vh hVh uth hu epsh _ ⟨sb, hsb, hGG⟩
  haveI := hj.2.2
  haveI := isRegularLocalRing_sliceScaledNormalization P jH hP hj
  haveI := essFiniteType_sliceScaledNormalization P jH hP
  have hQ := twistedPrime_isPrime P jH hP hc hVh hu epsh hj
  have hq := twistedPrimeSharp_isPrime P jH hP hc hVh hu epsh hj
  have hind := isLocalIndEtaleOver_localizationAt_primeBelow (sliceScaledNormalization_le_RH P jH) (isLocalIndEtaleOver_sliceScaledNormalization_RH P jH hP hj) _ hQ
  obtain ⟨hle, -⟩ := id hind
  haveI := isRegularLocalRing_localizationAt _ _ hq
  haveI := essFiniteType_localizationAt _ _ hq
  haveI := isLocalRing_localizationAt _ _ hQ
  refine ⟨fun i => ⟨sb i, hle (sb i).2⟩, hsb, ?_⟩
  exact gg_of_gg_isLocalIndEtaleOver (S := localizationAt (P.sliceScaledNormalization jH) (twistedPrimeSharp P jH hP hc hVh hu epsh)) (lie_mem_sliceFoliation P jH hP hj) hle hind
    (fun x hx => by
      obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_div_sliceScaledNormalization_of_mem_sliceField P jH x hx
      exact ⟨a, le_localizationAt _ _ hq ha, b, le_localizationAt _ _ hq hb, hb0, e⟩) sb _ (fun _ => rfl) hGG

end Foliation.AllRanks.Local.Slicing
