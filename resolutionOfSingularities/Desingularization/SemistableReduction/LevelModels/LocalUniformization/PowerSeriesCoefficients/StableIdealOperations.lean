import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralClosureIdealCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem integralClosureIdeal_radicalIdeal_of_isStable (hT : TorusPresentationProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hId : IdealSheafProperties vk) (hI : IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) ∧ ∀ R ∈ W, ∀ p, IsMember c R p → MapsCoeffsInto p.τ (radicalIdeal J R) := by
  intro K _ _ j F V c W J hW hG he hinv
  obtain ⟨hJ, hGJ, hst⟩ := hinv
  have hcoef : ∀ R ∈ W, ∀ p, IsMember c R p → ∀ f ∈ J R, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R)) (p.τ f) := by
    intro R hR p hp f hf
    rcases hp with rfl | ⟨m, hm, hp⟩
    · have := ((hT.invIdl_iff c.isTor hG hJ).1 hGJ R hR) f hf
      exact fun d => subset_integralClosureIdeal hI (this d)
    · exact hst m hm R hR p hp f hf
  have hsub : ∀ R ∈ W, J R ⊆ R := fun R hR => (hId.at_pt (isOpenSubspace_self hV hW) hJ hR).1
  refine ⟨⟨hI.idl hJ, fun R hR p hp => ?_⟩, fun R hR p hp => ?_⟩
  · have hpt := hB.pt (isPoint_of_mem_of_isSeparatedVariety hV hW hR)
    exact hK.kicl p.τ (Or.inl (isPoint_of_mem_of_isSeparatedVariety hV hW hR)) p.lev hpt.2.1 (he R hR p hp) (hsub R hR)
      (by obtain ⟨-, h2, T, hT, -, hJT⟩ := hId.at_pt (isOpenSubspace_self hV hW) hJ hR; exact ⟨T, hT, (h2.trans hJT).symm⟩)
      (hcoef R hR p hp)
  · have hpt := hB.pt (isPoint_of_mem_of_isSeparatedVariety hV hW hR)
    exact hK.krad p.τ (he R hR p hp) (hsub R hR)
      fun f hf d => hI.sub hpt.2.1 (hsub R hR) (hcoef R hR p hp f hf d)

theorem isStable_and_isStrictlyStable_idealAdd_idealMul_idealPow (hK : CoeffPreservationProperties vk) (hId : IdealSheafProperties vk) (hI : IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W I J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (idealAdd I J) ∧ IsStable c W (idealMul I J) ∧ ∀ n, IsStable c W (idealPow I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (idealAdd I J) ∧ IsStrictlyStable c W (idealMul I J) ∧ ∀ n, IsStrictlyStable c W (idealPow I n)) := by
  intro K _ _ j F V c W I J _ _ he
  constructor
  · rintro ⟨hI1, hI2, hI3⟩ ⟨hJ1, hJ2, hJ3⟩
    obtain ⟨hm1, ha1, hp1, -, -⟩ := hId.ops hI1 hJ1
    obtain ⟨hm2, ha2, hp2, -, -⟩ := hId.ops_inv hI1 hI2 hJ2
    have kR : ∀ m ∈ c.M, ∀ R ∈ W, ∀ p ∈ m.presentationsAt R, MapsCoeffsInto p.τ R :=
      fun m hm R hR p hp => he R hR p (Or.inr ⟨m, hm, hp⟩)
    have hsp : ∀ X : IdealSheaf vk K, (∀ m ∈ c.M, m.StabilizesIdeal W X) → ∀ m ∈ c.M, ∀ R ∈ W, ∀ p ∈ m.presentationsAt R,
        ∀ f ∈ Submodule.span R (X R), HasCoeffsIn (Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (X R)) : Set K) (p.τ f) :=
      fun X hX m hm R hR p hp f hf => hK.kspan p.τ (kR m hm R hR p hp)
        (fun g hg d => subset_span (hX m hm R hR p hp g hg d)) f hf
    refine ⟨⟨ha1, ha2, fun m hm R hR p hp f hf => ?_⟩, ⟨hm1, hm2, fun m hm R hR p hp f hf => ?_⟩,
      fun n => ⟨hp1 n, hp2 n, fun m hm R hR p hp f hf => ?_⟩⟩
    · have h := hK.kspan p.τ (kR m hm R hR p hp) (S := I R ∪ J R) (T := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R)) ?_ f hf
      · intro d
        have := h d
        rwa [show span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R) from hI.span.1] at this
      · rintro g (hg | hg) d
        · have hs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R) :=
            hI.mono le_rfl (fun x hx => subset_integralClosureIdeal hI (subset_span (Or.inl hx)))
          rw [show span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R) from hI.span.1]
          exact hs (hI3 m hm R hR p hp g hg d)
        · have hs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R) :=
            hI.mono le_rfl (fun x hx => subset_integralClosureIdeal hI (subset_span (Or.inr hx)))
          rw [show span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealAdd I J R) from hI.span.1]
          exact hs (hJ3 m hm R hR p hp g hg d)
    · intro d
      rw [idealMul_eq] at hf ⊢
      exact span_integralClosureIdeal_mul_subset hI (hasCoeffsIn_mul_of_mem_mul p.τ (hsp I hI3 m hm R hR p hp) (hsp J hJ3 m hm R hR p hp) f hf d)
    · exact hasCoeffsIn_integralClosureIdeal_pow hI p.τ (kR m hm R hR p hp) (hsp I hI3 m hm R hR p hp) n f hf
  · rintro ⟨hI1, hIk⟩ ⟨hJ1, hJk⟩
    obtain ⟨hm1, ha1, hp1, -, -⟩ := hId.ops hI1 hJ1
    have hsp : ∀ X : IdealSheaf vk K, (∀ R ∈ W, ∀ p, IsMember c R p → MapsCoeffsInto p.τ (X R)) → ∀ R ∈ W, ∀ p, IsMember c R p →
        ∀ f ∈ Submodule.span R (X R), HasCoeffsIn (Submodule.span R (X R) : Set K) (p.τ f) :=
      fun X hX R hR p hp f hf => hK.kspan p.τ (he R hR p hp)
        (fun g hg d => subset_span (hX R hR p hp g hg d)) f hf
    refine ⟨⟨ha1, fun R hR p hp => ?_⟩, ⟨hm1, fun R hR p hp => ?_⟩, fun n => ⟨hp1 n, fun R hR p hp => ?_⟩⟩
    · refine hK.kspan p.τ (he R hR p hp) (S := I R ∪ J R) (T := I R ∪ J R) ?_
      rintro g (hg | hg) d
      · exact subset_span (Or.inl (hIk R hR p hp g hg d))
      · exact subset_span (Or.inr (hJk R hR p hp g hg d))
    · intro f hf d
      rw [idealMul_eq] at hf ⊢
      exact hasCoeffsIn_mul_of_mem_mul p.τ (hsp I hIk R hR p hp) (hsp J hJk R hR p hp) f hf d
    · intro f hf d
      exact hasCoeffsIn_pow p.τ (he R hR p hp) (hsp I hIk R hR p hp) n f hf d

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdeals
