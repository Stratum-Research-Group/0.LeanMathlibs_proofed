import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.PartialRegularSystem
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.RegularPartialSystems
open IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.associated_multiset_prod {A : Type u} [CommMonoid A] {β : Type*} (F : Multiset A) (f : A → β) (z : β → A)
    (h : ∀ q ∈ F, Associated q (z (f q))) : Associated F.prod ((F.map f).map z).prod := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons a F ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a F)).mul_mul (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.span_eq_monomial_of_regular_partial_system {A : Type u} [CommRing A] [IsRegularLocalRing A] {m : ℕ} (z : Fin m → A) (hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z)
    (g : A) (hg : ∀ P : Ideal A, P.IsPrime → g ∈ P → ∃ i, z i ∈ P) :
    ∃ (s : ℕ) (x : Fin s → A) (α : Fin s → ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x ∧ (∀ l, 1 ≤ α l) ∧
      Ideal.span {g} = Ideal.span {∏ l, x l ^ α l} := by
  classical
  obtain ⟨hd, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.regularLocalRingsAreFactorial.{u} A
  have hufd : UniqueFactorizationMonoid A := hu
  have hpr : ∀ i, Prime (z i) := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.prime_of_toCotangent_ne_zero (z i) (hz.1 i) (hz.2.ne_zero i)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hg ⊥ Ideal.isPrime_bot (Ideal.zero_mem _)
    exact (hpr i).ne_zero ((Submodule.mem_bot A).1 hi)
  by_cases hm : Nonempty (Fin m)
  swap
  · have hgu : IsUnit g := by
      by_contra hgu
      obtain ⟨i, -⟩ := hg (maximalIdeal A) (maximalIdeal.isMaximal A).isPrime hgu
      exact hm ⟨i⟩
    exact ⟨0, Fin.elim0, Fin.elim0, ⟨fun l => Fin.elim0 l, linearIndependent_empty_type⟩, fun l => Fin.elim0 l, by
      rw [Finset.univ_eq_empty, Finset.prod_empty, Ideal.span_singleton_eq_top.2 hgu, Ideal.span_singleton_one]⟩
  have hfac : ∀ q ∈ UniqueFactorizationMonoid.factors g, ∃ i, Associated q (z i) := by
    intro q hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_factor q hq
    have hqg : g ∈ Ideal.span {q} := Ideal.mem_span_singleton.2 (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    obtain ⟨i, hi⟩ := hg _ ((Ideal.span_singleton_prime hqp.ne_zero).2 hqp) hqg
    exact ⟨i, hqp.irreducible.associated_of_dvd (hpr i).irreducible (Ideal.mem_span_singleton.1 hi)⟩
  choose! fi hfi using hfac
  let F := UniqueFactorizationMonoid.factors g
  let M : Multiset (Fin m) := F.map fi
  have h1 : Associated g ((M.map z).prod) :=
    (UniqueFactorizationMonoid.factors_prod hg0).symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.associated_multiset_prod F fi z hfi)
  have h2 : (M.map z).prod = ∏ j ∈ M.toFinset, z j ^ M.count j := Finset.prod_multiset_map_count M z
  let T := M.toFinset
  let e := T.equivFin
  let ι : Fin T.card → Fin m := fun l => (e.symm l).1
  have hι : Function.Injective ι := fun l l' h => e.symm.injective (Subtype.ext h)
  refine ⟨T.card, fun l => z (ι l), fun l => M.count (ι l), ⟨fun l => hz.1 _, hz.2.comp ι hι⟩,
    fun l => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e.symm l).2), ?_⟩
  rw [Ideal.span_singleton_eq_span_singleton]
  refine h1.trans (Associated.of_eq ?_)
  rw [h2, ← Finset.prod_coe_sort M.toFinset (fun j => z j ^ M.count j)]
  exact (Equiv.prod_comp e.symm (fun j : M.toFinset => z j.1 ^ M.count j.1)).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.RegularPartialSystems
