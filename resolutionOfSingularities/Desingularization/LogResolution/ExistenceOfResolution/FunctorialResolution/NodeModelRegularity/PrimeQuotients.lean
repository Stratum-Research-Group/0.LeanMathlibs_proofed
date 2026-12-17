import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.Derivations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NormalSubschemes
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.PrimeQuotients
open IsLocalRing

universe u

section
section

variable (p : ℕ) [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.span_prime_eq_maximalIdeal : Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)} = maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p), Ideal.map_span,
    Set.image_singleton]
  congr 2
  simp

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isMaximal_span_prime : (Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}).IsMaximal := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.span_prime_eq_maximalIdeal]
  exact maximalIdeal.isMaximal _

variable {σ : Type*} [Finite σ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularRing_mvPolynomial_quotient_prime :
    IsRegularRing (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Ideal.span {MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}) := by
  let _ : Field (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p ⧸ Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}) := Ideal.Quotient.field _
  have e := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ)
    (Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)})
  have hI : (Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}).map
      (MvPolynomial.C : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) =
      Ideal.span {MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact IsRegularRing.of_ringEquiv (e.toRingEquiv.trans (Ideal.quotEquivOfEq hI))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_ne_zero : (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) : MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ≠ 0 := by
  rw [Ne, MvPolynomial.C_eq_zero]
  exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_not_mem_maximalIdeal_sq_of_comap
    (Qb : Ideal (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Ideal.span {MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}))
    [Qb.IsPrime] :
    algebraMap (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (Localization.AtPrime (Qb.comap (Ideal.Quotient.mk _)))
      (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∉ maximalIdeal (Localization.AtPrime (Qb.comap (Ideal.Quotient.mk _))) ^ 2 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularRing_mvPolynomial_quotient_prime.{u} p (σ := σ)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.not_mem_maximalIdeal_sq_of_ker_le_span (T' := Localization.AtPrime Qb)
    (Localization.localRingHom (Qb.comap (Ideal.Quotient.mk _)) Qb (Ideal.Quotient.mk _) rfl)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.localRingHom_quotient_surjective (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) Qb) ?_ ?_
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) Qb)
  · intro h
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_ne_zero p (σ := σ)
    exact IsLocalization.injective (Localization.AtPrime (Qb.comap (Ideal.Quotient.mk
      (Ideal.span {MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}))))
      (Ideal.primeCompl_le_nonZeroDivisors (Qb.comap (Ideal.Quotient.mk
      (Ideal.span {MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)})))) (h.trans (map_zero _).symm)
  · rw [Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_not_mem_maximalIdeal_sq (Q : Ideal (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Q.IsPrime]
    (hQ : MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∈ Q) :
    algebraMap (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (Localization.AtPrime Q)
      (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∉ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  set mk := Ideal.Quotient.mk (Ideal.span {MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)} :
    Ideal (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
  have hker : RingHom.ker mk ≤ Q := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact hQ
  have hQb : (Q.map mk).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hc : (Q.map mk).comap mk = Q :=
    (Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective Q).trans (sup_eq_left.2 hker)
  have key : ∀ (Q' : Ideal (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Q'.IsPrime], Q' = Q →
      algebraMap (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (Localization.AtPrime Q')
        (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∉ maximalIdeal (Localization.AtPrime Q') ^ 2 →
      algebraMap (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (Localization.AtPrime Q)
        (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∉ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
    intro Q' _ h
    subst h
    exact id
  exact key _ hc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_not_mem_maximalIdeal_sq_of_comap p (Q.map mk))

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.PrimeQuotients
