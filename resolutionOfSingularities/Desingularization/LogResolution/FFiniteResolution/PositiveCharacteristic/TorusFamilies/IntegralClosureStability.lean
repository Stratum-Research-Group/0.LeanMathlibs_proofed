import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.IntegralClosureIdealCoeffs
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem isStrictlyStable_integralClosureIdeal_and_radicalIdeal_of_isStable (hT : TorusPresentationProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable c W (radicalIdeal J) := by
  intro K _ _ j F V c W J hW hG he hinv
  obtain ⟨hJ, hGJ, hst⟩ := hinv
  have hcoef : ∀ R ∈ W, ∀ p, IsMember c R p → ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) (p.τ f) := by
    intro R hR p hp f hf
    rcases hp with rfl | ⟨m, hm, hp⟩
    · have := ((hT.invIdl_iff c.isTor hG hJ).1 hGJ R hR) f hf
      exact fun d => subset_integralClosureIdeal hI (this d)
    · exact hst m hm R hR p hp f hf
  have hsub : ∀ R ∈ W, J R ⊆ R := fun R hR => (hId.at_pt (isOpenIn_self hV hW) hJ hR).1
  refine ⟨⟨hI.idl hJ, fun R hR p hp => ?_⟩, ⟨(hId.ops hJ hJ).2.2.2.1, fun R hR p hp => ?_⟩⟩
  · have hpt := hB.pt (isPoint_of_mem hV hW hR)
    exact hK.kicl p.τ hpt.2.2.2.1 hpt.2.1 (he R hR p hp) (hsub R hR) (hcoef R hR p hp)
  · have hpt := hB.pt (isPoint_of_mem hV hW hR)
    exact hK.krad p.τ (he R hR p hp) (hsub R hR)
      fun f hf d => hI.sub hpt.2.1 (hsub R hR) (hcoef R hR p hp f hf d)

theorem isStable_and_isStrictlyStable_add_mul_pow_of_isEquivariant (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W I J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (addIdeal I J) ∧ IsStable c W (mulIdeal I J) ∧ ∀ n, IsStable c W (powIdeal I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (addIdeal I J) ∧ IsStrictlyStable c W (mulIdeal I J) ∧ ∀ n, IsStrictlyStable c W (powIdeal I n)) := by
  intro K _ _ j F V c W I J _ _ he
  constructor
  · rintro ⟨hI1, hI2, hI3⟩ ⟨hJ1, hJ2, hJ3⟩
    obtain ⟨hm1, ha1, hp1, -, -⟩ := hId.ops hI1 hJ1
    obtain ⟨hm2, ha2, hp2, -, -⟩ := hId.ops_inv hI1 hI2 hJ2
    have kR : ∀ m ∈ c.M, ∀ R ∈ W, ∀ p ∈ m.presentationsAt R, Preserves p.τ R :=
      fun m hm R hR p hp => he R hR p (Or.inr ⟨m, hm, hp⟩)
    have hsp : ∀ X : IdealSheaf k K, (∀ m ∈ c.M, m.StabilizesIdeal W X) → ∀ m ∈ c.M, ∀ R ∈ W, ∀ p ∈ m.presentationsAt R,
        ∀ f ∈ Submodule.span R (X R), HasCoeffsIn (Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (X R)) : Set K) (p.τ f) :=
      fun X hX m hm R hR p hp f hf => hK.kspan p.τ (kR m hm R hR p hp)
        (fun g hg d => subset_spanIn (hX m hm R hR p hp g hg d)) f hf
    refine ⟨⟨ha1, ha2, fun m hm R hR p hp f hf => ?_⟩, ⟨hm1, hm2, fun m hm R hR p hp f hf => ?_⟩,
      fun n => ⟨hp1 n, hp2 n, fun m hm R hR p hp f hf => ?_⟩⟩
    · have h := hK.kspan p.τ (kR m hm R hR p hp) (S := I R ∪ J R) (T := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R)) ?_ f hf
      · intro d
        have := h d
        rwa [show spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) from hI.span.1] at this
      · rintro g (hg | hg) d
        · have hs : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) :=
            hI.mono le_rfl (fun x hx => subset_integralClosureIdeal hI (subset_spanIn (Or.inl hx)))
          rw [show spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) from hI.span.1]
          exact hs (hI3 m hm R hR p hp g hg d)
        · have hs : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) :=
            hI.mono le_rfl (fun x hx => subset_integralClosureIdeal hI (subset_spanIn (Or.inr hx)))
          rw [show spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) from hI.span.1]
          exact hs (hJ3 m hm R hR p hp g hg d)
    · intro d
      rw [mulIdeal_apply_eq_span_mul] at hf ⊢
      exact span_integralClosureIdeal_mul_subset hI (hasCoeffsIn_mul_submodule p.τ (hsp I hI3 m hm R hR p hp) (hsp J hJ3 m hm R hR p hp) f hf d)
    · exact hasCoeffsIn_integralClosureIdeal_pow hI p.τ (kR m hm R hR p hp) (hsp I hI3 m hm R hR p hp) n f hf
  · rintro ⟨hI1, hIk⟩ ⟨hJ1, hJk⟩
    obtain ⟨hm1, ha1, hp1, -, -⟩ := hId.ops hI1 hJ1
    have hsp : ∀ X : IdealSheaf k K, (∀ R ∈ W, ∀ p, IsMember c R p → Preserves p.τ (X R)) → ∀ R ∈ W, ∀ p, IsMember c R p →
        ∀ f ∈ Submodule.span R (X R), HasCoeffsIn (Submodule.span R (X R) : Set K) (p.τ f) :=
      fun X hX R hR p hp f hf => hK.kspan p.τ (he R hR p hp)
        (fun g hg d => subset_spanIn (hX R hR p hp g hg d)) f hf
    refine ⟨⟨ha1, fun R hR p hp => ?_⟩, ⟨hm1, fun R hR p hp => ?_⟩, fun n => ⟨hp1 n, fun R hR p hp => ?_⟩⟩
    · refine hK.kspan p.τ (he R hR p hp) (S := I R ∪ J R) (T := I R ∪ J R) ?_
      rintro g (hg | hg) d
      · exact subset_spanIn (Or.inl (hIk R hR p hp g hg d))
      · exact subset_spanIn (Or.inr (hJk R hR p hp g hg d))
    · intro f hf d
      rw [mulIdeal_apply_eq_span_mul] at hf ⊢
      exact hasCoeffsIn_mul_submodule p.τ (hsp I hIk R hR p hp) (hsp J hJk R hR p hp) f hf d
    · intro f hf d
      exact hasCoeffsIn_pow_of_preserves p.τ (he R hR p hp) (hsp I hIk R hR p hp) n f hf d

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
