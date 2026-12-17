import Desingularization.SemistableReduction.SeriesFamilies.IntegralClosureStability
import Desingularization.SemistableReduction.SeriesFamilies.MulIdealCoeffs
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableIdealMembership
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StrictStability
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.StrictStability
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BallFamilies hiding PresentationChainWordProperties ChainLiftsToBlowupOpen IsEquivariant GaussPointGenerizationProperties IsStable IsInvariantPoint ChainLiftsToEquivariant IsMember IsStrictlyStable SamePresentations StrictStability.integralClosureIdeal_radicalIdeal_isStrictlyStable StrictStability.isLocalSubalgebra_of_mem_variety StrictStability.isPoint_of_mem_variety StrictStability.le_of_mem_spec StrictStability.isMember_mono_of_isLocalSubalgebra StrictStability.isOpenIn_self StrictStability.add_mul_pow_preserve_stability StrictStability.isStrictlyStable_iff_isStable_and_forall_families StrictStability.subset_integralClosure StrictStability.subset_spanIn StableIdealSheafProperties
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u
variable {k : Type u} [Field k]

theorem isStrictlyStable_integralClosureIdeal_and_radicalIdeal_of_isStable (hT : HasTorusPresentations k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable c W (radicalIdeal J) := by
  intro K _ _ j F V c W J hW hG he hinv
  obtain ⟨hJ, hGJ, hst⟩ := hinv
  have hcoef : ∀ R ∈ W, ∀ p, IsChainPresentation c R p → ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (p.τ f) := by
    intro R hR p hp f hf
    rcases hp with rfl | ⟨m, hm, hp⟩
    · have h0 := ((hT.invIdl_iff c.isTor hG hJ).1 hGJ R hR) f hf
      exact fun d => subset_icl hI (h0 d)
    · exact hst m hm R hR p hp f hf
  have hsub : ∀ R ∈ W, J R ⊆ R := fun R hR => (hId.at_pt (isOpenSubspace_self hV hW) hJ hR).1
  refine ⟨⟨hI.idl hJ, fun R hR p hp => ?_⟩, ⟨(hId.ops hJ hJ).2.2.2.1, fun R hR p hp => ?_⟩⟩
  · have hpt := hB.pt (isPt_of_mem hV hW hR)
    exact hK.kicl p.τ hpt.2.2.2.1 hpt.2.1 (he R hR p hp) (hsub R hR) (hcoef R hR p hp)
  · have hpt := hB.pt (isPt_of_mem hV hW hR)
    exact hK.krad p.τ (he R hR p hp) (hsub R hR)
      fun f hf d => hI.sub hpt.2.1 (hsub R hR) (hcoef R hR p hp f hf d)

theorem addI_mulI_powI_preserve_inv (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {W I J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (addIdeal I J) ∧ IsStable c W (mulIdeal I J) ∧ ∀ n, IsStable c W (powIdeal I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (addIdeal I J) ∧ IsStrictlyStable c W (mulIdeal I J) ∧ ∀ n, IsStrictlyStable c W (powIdeal I n)) := by
  intro K _ _ j F V c W I J _ _ he
  constructor
  · rintro ⟨hI1, hI2, hI3⟩ ⟨hJ1, hJ2, hJ3⟩
    obtain ⟨hm1, ha1, hp1, -, -⟩ := hId.ops hI1 hJ1
    obtain ⟨hm2, ha2, hp2, -, -⟩ := hId.ops_inv hI1 hI2 hJ2
    have kR : ∀ m ∈ c.M, ∀ R ∈ W, ∀ p ∈ m.presAt R, PreservesCoeffs p.τ R :=
      fun m hm R hR p hp => he R hR p (Or.inr ⟨m, hm, hp⟩)
    have hsp : ∀ X : Desingularization.LogRegularModels.IdealSheaf k K, (∀ m ∈ c.M, m.IsStable W X) → ∀ m ∈ c.M, ∀ R ∈ W, ∀ p ∈ m.presAt R,
        ∀ f ∈ Submodule.span R (X R), HasCoeffsIn (Submodule.span R (Desingularization.LogRegularModels.integralClosureIdeal R (X R)) : Set K) (p.τ f) :=
      fun X hX m hm R hR p hp f hf => hK.kspan p.τ (kR m hm R hR p hp)
        (fun g hg d => subset_spanIn (hX m hm R hR p hp g hg d)) f hf
    refine ⟨⟨ha1, ha2, fun m hm R hR p hp f hf => ?_⟩, ⟨hm1, hm2, fun m hm R hR p hp f hf => ?_⟩,
      fun n => ⟨hp1 n, hp2 n, fun m hm R hR p hp f hf => ?_⟩⟩
    · have hspan : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.integralClosureIdeal R (addIdeal I J R)) = Desingularization.LogRegularModels.integralClosureIdeal R (addIdeal I J R) := hI.span.1
      have h := hK.kspan p.τ (kR m hm R hR p hp) (S := I R ∪ J R) (T := Desingularization.LogRegularModels.integralClosureIdeal R (addIdeal I J R)) ?_ f hf
      · intro d
        have h1 := h d
        rwa [hspan] at h1
      · rintro g (hg | hg) d
        · have hs : Desingularization.LogRegularModels.integralClosureIdeal R (I R) ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (addIdeal I J R) :=
            hI.mono le_rfl (fun x hx => subset_icl hI (subset_spanIn (Or.inl hx)))
          rw [hspan]
          exact hs (hI3 m hm R hR p hp g hg d)
        · have hs : Desingularization.LogRegularModels.integralClosureIdeal R (J R) ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (addIdeal I J R) :=
            hI.mono le_rfl (fun x hx => subset_icl hI (subset_spanIn (Or.inr hx)))
          rw [hspan]
          exact hs (hJ3 m hm R hR p hp g hg d)
    · intro d
      rw [mulIdeal_apply] at hf ⊢
      exact integralClosure_span_mul_subset hI (hasCoeffsIn_mul_of_hasCoeffsIn p.τ (hsp I hI3 m hm R hR p hp) (hsp J hJ3 m hm R hR p hp) f hf d)
    · exact hasCoeffsIn_integralClosure_pow hI p.τ (kR m hm R hR p hp) (hsp I hI3 m hm R hR p hp) n f hf
  · rintro ⟨hI1, hIk⟩ ⟨hJ1, hJk⟩
    obtain ⟨hm1, ha1, hp1, -, -⟩ := hId.ops hI1 hJ1
    have hsp : ∀ X : Desingularization.LogRegularModels.IdealSheaf k K, (∀ R ∈ W, ∀ p, IsChainPresentation c R p → PreservesCoeffs p.τ (X R)) → ∀ R ∈ W, ∀ p, IsChainPresentation c R p →
        ∀ f ∈ Submodule.span R (X R), HasCoeffsIn (Submodule.span R (X R) : Set K) (p.τ f) :=
      fun X hX R hR p hp f hf => hK.kspan p.τ (he R hR p hp)
        (fun g hg d => subset_spanIn (hX R hR p hp g hg d)) f hf
    refine ⟨⟨ha1, fun R hR p hp => ?_⟩, ⟨hm1, fun R hR p hp => ?_⟩, fun n => ⟨hp1 n, fun R hR p hp => ?_⟩⟩
    · refine hK.kspan p.τ (he R hR p hp) (S := I R ∪ J R) (T := I R ∪ J R) ?_
      rintro g (hg | hg) d
      · exact subset_spanIn (Or.inl (hIk R hR p hp g hg d))
      · exact subset_spanIn (Or.inr (hJk R hR p hp g hg d))
    · intro f hf d
      rw [mulIdeal_apply] at hf ⊢
      exact hasCoeffsIn_mul_of_hasCoeffsIn p.τ (hsp I hIk R hR p hp) (hsp J hJk R hR p hp) f hf d
    · intro f hf d
      exact hasCoeffsIn_pow p.τ (he R hR p hp) (hsp I hIk R hR p hp) n f hf d

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StrictStability
