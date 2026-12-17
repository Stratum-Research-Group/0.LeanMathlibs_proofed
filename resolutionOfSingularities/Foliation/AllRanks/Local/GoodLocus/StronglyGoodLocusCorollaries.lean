import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Statement.RationalCharts Foliation.Statement

theorem exists_isMaximal_le_not_mem_of_isJacobsonRing {R : Type*} [CommRing R] [IsJacobsonRing R] (P : Ideal R) [hP : P.IsPrime] {h : R}
    (hh : h ∉ P) : ∃ M : Ideal R, M.IsMaximal ∧ P ≤ M ∧ h ∉ M := by
  have hj : P.jacobson = P := IsJacobsonRing.out inferInstance hP.isRadical
  rw [← hj] at hh
  simp only [Ideal.jacobson, Submodule.mem_sInf, not_forall] at hh
  obtain ⟨M, ⟨hPM, hM⟩, hhM⟩ := hh
  exact ⟨M, hM, hPM, hhM⟩

theorem isStronglyGood_of_le_of_isOpen_isStronglyGood_locus (h8 : StronglyGoodLocusOpen.{u}) {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (hreg : ∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q))
    {TT : Submodule B (Derivation k B B)} (hF : Module.Free B TT) (hFin : Module.Finite B TT) (hI : IsInvolutive TT)
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) (hQ : IsStronglyGood (localizeDerivationModule TT Q)) : IsStronglyGood (localizeDerivationModule TT P) := by
  obtain ⟨g, hg, hall⟩ := h8 k B hreg TT hF hFin hI Q hQ
  exact hall P fun hgP => hg (hPQ hgP)

theorem isStronglyGood_iff_closedPoints_of_isOpen_isStronglyGood_locus (h8 : StronglyGoodLocusOpen.{u}) : StronglyGoodIffAtClosedPoints.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI P _
  have hJac : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have h1P : (1 : B) ∉ P := fun h => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 h)
  by_cases hP : IsStronglyGood (localizeDerivationModule TT P)
  · obtain ⟨g, hg, hall⟩ := h8 k B hreg TT hF hFin hI P hP
    refine ⟨g, hg, ⟨fun _ => ?_, fun _ => hP⟩, ⟨fun _ => ⟨1, h1P, fun M _ _ hgM _ => hall M hgM⟩, fun _ => hP⟩⟩
    obtain ⟨M, hM, hPM, hgM⟩ := exists_isMaximal_le_not_mem_of_isJacobsonRing P hg
    exact ⟨M, hM, hPM, hgM, @hall M hM.isPrime hgM⟩
  · refine ⟨1, h1P, ⟨fun h => absurd h hP, ?_⟩, ⟨fun h => absurd h hP, ?_⟩⟩
    · rintro ⟨M, hM, hPM, _, hSG⟩
      exact absurd (@isStronglyGood_of_le_of_isOpen_isStronglyGood_locus h8 k _ _ _ B _ _ _ _ hreg TT hF hFin hI P M _ hM.isPrime hPM hSG) hP
    · rintro ⟨h, hh, hall⟩
      obtain ⟨M, hM, hPM, hhM⟩ := exists_isMaximal_le_not_mem_of_isJacobsonRing P hh
      have h1M : (1 : B) ∉ M := fun h1 => hM.ne_top ((Ideal.eq_top_iff_one _).2 h1)
      exact absurd (@isStronglyGood_of_le_of_isOpen_isStronglyGood_locus h8 k _ _ _ B _ _ _ _ hreg TT hF hFin hI P M _ hM.isPrime hPM
        (@hall M hM hPM h1M hhM)) hP

theorem exists_finset_subset_span_of_isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R] (S : Set R) :
    ∃ t : Finset R, (↑t : Set R) ⊆ S ∧ ∀ g ∈ S, g ∈ Ideal.span (↑t : Set R) := by
  classical
  obtain ⟨I, ⟨t, htS, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian R R)
    {I : Ideal R | ∃ t : Finset R, (↑t : Set R) ⊆ S ∧ I = Ideal.span (↑t : Set R)} ⟨⊥, ∅, by simp, by simp⟩
  refine ⟨t, htS, fun g hg => ?_⟩
  by_contra hgt
  have hins : (↑(insert g t) : Set R) ⊆ S := by
    rw [Finset.coe_insert]; exact Set.insert_subset hg htS
  refine hmax _ ⟨insert g t, hins, rfl⟩ (lt_of_le_of_ne (Ideal.span_mono (by simp)) fun he => hgt ?_)
  rw [he]; exact Ideal.subset_span (by simp)

theorem isStronglyGood_closedPoints_constructible_of_isOpen_isStronglyGood_locus (h8 : StronglyGoodLocusOpen.{u}) : ClosedStronglyGoodPointsConstructible.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI
  classical
  have hNoeth : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨t, htS, hspan⟩ := exists_finset_subset_span_of_isNoetherianRing
    {g : B | ∀ (Q' : Ideal B) [Q'.IsPrime], g ∉ Q' → IsStronglyGood (localizeDerivationModule TT Q')}
  refine ⟨t.card, fun _ => ⊥, fun i => (t.equivFin.symm i : B), fun M hM => ⟨fun hSG => ?_, ?_⟩⟩
  · obtain ⟨g, hg, hall⟩ := h8 k B hreg TT hF hFin hI M hSG
    by_contra hno
    simp only [bot_le, true_and, not_exists, not_not] at hno
    have ht : Ideal.span (↑t : Set B) ≤ M := by
      rw [Ideal.span_le]
      intro x hx
      have := hno (t.equivFin ⟨x, hx⟩)
      simpa using this
    exact hg (ht (hspan g fun Q' _ hgQ' => hall Q' hgQ'))
  · rintro ⟨i, -, hi⟩
    exact htS (t.equivFin.symm i).2 M hi

theorem preservingDerivationsInValuationSpan_iff_isStronglyGood_of_isStronglyGood_closedPoint_isOpen_preservingDerivationsInValuationSpan (h4 : ValuationSpanImpliesStronglyGood.{u}) (h8a : StronglyGoodLocusOpen.{u}) (h8b : ValuationSpanOnStronglyGoodLocus.{u}) : ValuationSpanIffStronglyGoodAtClosedPoints.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ hreg TT hF hFin hI
  have allp : (∀ (M : Ideal B) [M.IsMaximal], IsStronglyGood (localizeDerivationModule TT M)) →
      ∀ (Q : Ideal B) [Q.IsPrime], IsStronglyGood (localizeDerivationModule TT Q) := by
    intro h Q hQ
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
    exact @isStronglyGood_of_le_of_isOpen_isStronglyGood_locus h8a k _ _ _ B _ _ _ _ hreg TT hF hFin hI Q M hQ hM.isPrime hQM (@h M hM)
  refine ⟨⟨fun h M hM => ?_, fun h μ hμ hc => ?_⟩, ⟨allp, fun h M hM => @h M hM.isPrime⟩⟩
  · exact @h4 k _ _ _ B _ _ _ _ L _ _ _ _ _ M hM (@hreg M hM.isPrime) TT hF hFin hI
      (fun μ hμ hcM => h μ hμ ⟨M, hM.isPrime, hcM⟩)
  · obtain ⟨Q, hQ, hcQ⟩ := hc
    exact @h8b k _ _ _ B _ _ _ _ L _ _ _ _ _ hreg TT hF hFin hI Q hQ (allp h Q) μ hμ hcQ

end Foliation.AllRanks.Local.GoodLocus
