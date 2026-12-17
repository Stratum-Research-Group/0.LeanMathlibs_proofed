import Mathlib
import Foliation.AllRanks.Local.GoodLocus.CohenChartConstruction

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing

attribute [local instance] Ideal.Quotient.field

theorem exists_sub_algebraMap_mem_maximalIdeal_atClosedPoint {k : Type u} [Field k] [IsAlgClosed k]
    {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (p : Ideal B) [p.IsMaximal] (z : Localization.AtPrime p) :
    ∃ c : k, z - algebraMap k (Localization.AtPrime p) c ∈ maximalIdeal (Localization.AtPrime p) := by
  have : Module.Finite k (B ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ p)
  have hsurj : Function.Surjective (algebraMap k (B ⧸ p)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ p)).2
  let e := IsLocalization.AtPrime.equivQuotMaximalIdeal p (Localization.AtPrime p)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ z))
  obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk p b)
  refine ⟨c, Ideal.Quotient.eq.1 ?_⟩
  have h1 : Ideal.Quotient.mk p b = Ideal.Quotient.mk p (algebraMap k B c) := by
    rw [← hc]; rfl
  calc Ideal.Quotient.mk _ z = e (e.symm (Ideal.Quotient.mk _ z)) := (e.apply_symm_apply _).symm
    _ = e (Ideal.Quotient.mk p b) := by rw [hb]
    _ = e (Ideal.Quotient.mk p (algebraMap k B c)) := by rw [h1]
    _ = Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime p) (algebraMap k B c)) :=
        IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk _ _ _
    _ = _ := by rw [← IsScalarTower.algebraMap_apply]

theorem cohenChartWithKernelExists : CohenChartWithKernelExists.{u} := by
  intro k _ _ _ B _ _ _ _ p _ hreg
  have : IsRegularLocalRing (Localization.AtPrime p) := hreg
  obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (Localization.AtPrime p)))
  let x : Fin s.card → Localization.AtPrime p := fun i => (s.equivFin.symm i : Localization.AtPrime p)
  have hrange : Set.range x = (s : Set (Localization.AtPrime p)) := by
    ext r
    constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
    · intro hr; exact ⟨s.equivFin ⟨r, hr⟩, by simp [x]⟩
  have hspan : Ideal.span (Set.range x) = maximalIdeal (Localization.AtPrime p) := by
    rw [hrange]; exact hs_span
  have hdim : (s.card : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p) := by
    rw [hs_card, IsRegularLocalRing.spanFinrank_maximalIdeal]
  have hres := exists_sub_algebraMap_mem_maximalIdeal_atClosedPoint (k := k) p
  exact ⟨s.card, x, cohenChart hspan hres hdim, cohenChart_injective hspan hres hdim,
    cohenChart_coord hspan hres hdim, hspan, fun N z h => mem_pow_of_cohenChart_mem_pow hspan hres hdim N z h⟩

theorem preservingDerivationsInValuationSpan_of_isStronglyGood_closedPoint_of_izumiLinearBound (hI : IzumiLinearBound.{u}) : StronglyGoodImpliesValuationSpan.{u} :=
  preservingDerivationsInValuationSpan_of_isStronglyGood_of_cohenChartWithKernelExists_izumiLinearBound cohenChartWithKernelExists hI

end Foliation.AllRanks.Local.GoodLocus
