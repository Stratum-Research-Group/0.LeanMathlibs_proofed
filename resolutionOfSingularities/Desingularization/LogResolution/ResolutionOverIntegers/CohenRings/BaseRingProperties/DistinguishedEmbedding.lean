import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.CompletionRingHomUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLiftOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RealValuationMaximalIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison IsLocalRing NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring (untiltValuationSubring mem_untiltValuationSubring_iff untiltValuationSubring_valuation_lt_one_iff)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem exists_isDistinguished_embedding_centered {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ}
    {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ)
    {k R A₀ : Type u} [CommRing k] (red : k →+* κ) (hs : Function.Surjective red) (hk : ∀ c, red c = 0 ↔ ¬ IsUnit c)
    [CommRing R] [IsLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R]
    (hnn : ∀ c : k, ¬ IsUnit c → algebraMap k R c ∈ maximalIdeal R)
    [CommRing A₀] [IsDomain A₀] [IsLocalRing A₀] [Algebra R A₀] [IsLocalHom (algebraMap R A₀)] (c : IsCompletionOf R A₀)
    (a : A₀) (ha : a ∈ maximalIdeal A₀) (ha0 : a ≠ 0) :
    ∃ (ξ : WittVector p O) (hξ : IsDistinguished V ξ) (_ : IsDomain (UntiltRing V ξ)) (_ : Algebra (FractionRing A₀) (UntiltField V ξ)),
      (∀ x : A₀, algebraMap (FractionRing A₀) (UntiltField V ξ) (algebraMap A₀ (FractionRing A₀) x) ∈ untiltValuationSubring V hξ) ∧
      ∀ x ∈ maximalIdeal A₀,
        (untiltValuationSubring V hξ).valuation (algebraMap (FractionRing A₀) (UntiltField V ξ) (algebraMap A₀ (FractionRing A₀) x)) < 1 := by
  have := c.noeth
  let X := A₀ ⧸ maximalIdeal A₀
  let g : R →+* X := (Ideal.Quotient.mk _).comp (algebraMap R A₀)
  have hg : Function.Surjective g := fun x => by
    obtain ⟨q, hq⟩ := c.res.2 x
    obtain ⟨r, rfl⟩ := residue_surjective q
    exact ⟨r, hq⟩
  have hker : RingHom.ker red ≤ RingHom.ker (g.comp (algebraMap k R)) := fun y hy =>
    Ideal.Quotient.eq_zero_iff_mem.2 (map_nonunit (algebraMap R A₀) _ (hnn y ((hk y).1 hy)))
  letI a1 : Algebra κ X := (red.liftOfSurjective hs ⟨g.comp (algebraMap k R), hker⟩).toAlgebra
  have hess : Algebra.EssFiniteType κ X := by
    letI : Algebra k κ := red.toAlgebra
    letI : Algebra k X := (g.comp (algebraMap k R)).toAlgebra
    have : IsScalarTower k R X := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k κ X := IsScalarTower.of_algebraMap_eq fun y =>
      (red.liftOfSurjective_comp_apply hs ⟨g.comp (algebraMap k R), hker⟩ y).symm
    have : Algebra.FiniteType R X := RingHom.finiteType_algebraMap.1 (RingHom.FiniteType.of_surjective _ hg)
    have : Algebra.EssFiniteType k X := Algebra.EssFiniteType.comp k R X
    exact Algebra.EssFiniteType.of_comp k κ X
  have hp : (p : A₀) ∈ maximalIdeal A₀ := by
    have h1 : ¬ IsUnit (p : k) := (hk _).1 (by rw [map_natCast]; exact CharP.cast_eq_zero κ p)
    have := map_nonunit (algebraMap R A₀) _ (hnn _ h1)
    rwa [map_natCast, map_natCast] at this
  obtain ⟨W, _, ψ, h0, h1⟩ := Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_dvr_hom_ker_eq_prime (⊥ : Ideal A₀) a ha (by rwa [Ideal.mem_bot])
  obtain ⟨ξ, η, hξ, hη⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.completeSeminormIsUntiltNorm V Λ κ red₀ s t φ hB hAC hF1 A₀ (maximalIdeal A₀) hp c.complete
    (fun x => Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation W (ψ x : FractionRing (A₀ ⧸ (⊥ : Ideal A₀))))
    ⟨by simp, by simp, fun x y => by simp, fun x y => by
      simp only [map_add, AddMemClass.coe_add]; exact Valuation.map_add _ _ _⟩
    (fun x => (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_le_one_iff W _).2 (ψ x).2) (fun x hx => (h1 x).2 hx)
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hdom := UntiltFieldNorm.isDomain V ξ hN hξ
  have hinj : Function.Injective ((algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp η) := by
    refine (IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ)).comp ((injective_iff_map_eq_zero η).2 fun x hx => ?_)
    have := hη x
    rw [hx, (UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ 0).2 rfl, eq_comm, Valuation.zero_iff] at this
    exact Ideal.mem_bot.1 ((h0 x).1 (Subtype.ext this))
  refine ⟨ξ, hξ, hdom, (IsFractionRing.lift hinj).toAlgebra, fun x => ?_, fun x hx => ?_⟩
  · exact (mem_untiltValuationSubring_iff V hξ _).2 ⟨η x, IsFractionRing.lift_algebraMap hinj x⟩
  · have e : IsFractionRing.lift (K := FractionRing A₀) hinj (algebraMap A₀ (FractionRing A₀) x) =
        algebraMap (UntiltRing V ξ) (UntiltField V ξ) (η x) := IsFractionRing.lift_algebraMap hinj x
    change (untiltValuationSubring V hξ).valuation (IsFractionRing.lift (K := FractionRing A₀) hinj _) < 1
    rw [e, untiltValuationSubring_valuation_lt_one_iff, hη]; exact (h1 x).2 hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
