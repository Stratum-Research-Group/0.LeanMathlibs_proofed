import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Statement.RationalCharts Foliation.Statement

theorem isOpen_of_stableUnderGeneralization_of_spreads {B : Type*} [CommRing B] [IsNoetherianRing B] (S : Ideal B → Prop)
    (hgen : ∀ P Q : Ideal B, P.IsPrime → Q.IsPrime → P ≤ Q → S Q → S P)
    (hspr : ∀ P : Ideal B, P.IsPrime → S P → ∃ f, f ∉ P ∧ ∀ Q : Ideal B, Q.IsPrime → P ≤ Q → f ∉ Q → S Q)
    (Q : Ideal B) (hQ : Q.IsPrime) (hSQ : S Q) : ∃ g, g ∉ Q ∧ ∀ Q' : Ideal B, Q'.IsPrime → g ∉ Q' → S Q' := by
  classical
  set T : Set (Ideal B) := {t | t.IsPrime ∧ ¬ S t} with hT
  set J : Ideal B := sInf T with hJ
  have hJt : ∀ t ∈ T, J ≤ t := fun t ht => sInf_le ht

  have key : ∀ q : Ideal B, q.IsPrime → J ≤ q → ¬ S q := by
    intro q hq hJq hSq
    have := hq
    obtain ⟨p, hpmin, hpq⟩ := Ideal.exists_minimalPrimes_le hJq
    have hpP : p.IsPrime := hpmin.1.1
    have hSp : S p := hgen p q hpP hq hpq hSq
    obtain ⟨f, hfp, hf⟩ := hspr p hpP hSp
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing B J
    set s : Finset (Ideal B) := hfin.toFinset.erase p with hs
    set J' : Ideal B := (p ⊔ Ideal.span {f}) ⊓ s.inf id with hJ'
    have hJ'J : J' ≤ J := by
      refine le_sInf fun t ht => ?_
      obtain ⟨htP, htS⟩ := ht
      have := htP
      obtain ⟨p', hp'min, hp't⟩ := Ideal.exists_minimalPrimes_le (hJt t ⟨htP, htS⟩)
      by_cases hpp : p' = p
      · subst hpp
        have hft : f ∈ t := by
          by_contra hft
          exact htS (hf t htP hp't hft)
        exact inf_le_left.trans (sup_le hp't ((Ideal.span_singleton_le_iff_mem _).2 hft))
      · have hp's : p' ∈ s := Finset.mem_erase.2 ⟨hpp, hfin.mem_toFinset.2 hp'min⟩
        exact inf_le_right.trans ((Finset.inf_le hp's).trans hp't)
    have hJ'p : J' ≤ p := hJ'J.trans hpmin.1.2
    rcases (Ideal.IsPrime.inf_le hpP).1 hJ'p with h1 | h2
    · exact hfp (h1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))
    · obtain ⟨p', hp's, hp'p⟩ := (Ideal.IsPrime.inf_le' hpP).1 h2
      obtain ⟨hne, hp'mem⟩ := Finset.mem_erase.1 hp's
      exact hne (Minimal.eq_of_le (show Minimal (fun q : Ideal B => q.IsPrime ∧ J ≤ q) p from hpmin)
        (show Minimal (fun q : Ideal B => q.IsPrime ∧ J ≤ q) p' from hfin.mem_toFinset.1 hp'mem).1 hp'p)
  by_contra hno
  push_neg at hno
  have hJQ : ¬ J ≤ Q := fun h => key Q hQ h hSQ
  obtain ⟨g, hgJ, hgQ⟩ := Set.not_subset.1 hJQ
  obtain ⟨Q', hQ'P, hgQ', hSQ'⟩ := hno g hgQ
  exact hgQ' (hJt Q' ⟨hQ'P, hSQ'⟩ hgJ)

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

def StronglyGoodStableUnderGeneralization : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∀ (P Q : Ideal B) [P.IsPrime] [Q.IsPrime], P ≤ Q →
      Statement.RationalCharts.IsStronglyGood (Statement.localizeDerivationModule TT Q) → Statement.RationalCharts.IsStronglyGood (Statement.localizeDerivationModule TT P)

def StronglyGoodSpreadsAlongClosure : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∀ (P : Ideal B) [P.IsPrime], Statement.RationalCharts.IsStronglyGood (Statement.localizeDerivationModule TT P) →
      ∃ f : B, f ∉ P ∧ ∀ (Q : Ideal B) [Q.IsPrime], P ≤ Q → f ∉ Q → Statement.RationalCharts.IsStronglyGood (Statement.localizeDerivationModule TT Q)

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

open Statement.RationalCharts Foliation.Statement

theorem isOpen_isStronglyGood_locus_of_generalization_spreads (hgen : StronglyGoodStableUnderGeneralization.{u}) (hspr : StronglyGoodSpreadsAlongClosure.{u}) : StronglyGoodLocusOpen.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI Q _ hQ
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨g, hg, hall⟩ := isOpen_of_stableUnderGeneralization_of_spreads (fun P => ∃ _ : P.IsPrime, IsStronglyGood (localizeDerivationModule TT P))
    (fun P Q hP hQ' hPQ ⟨_, hSQ⟩ => ⟨hP, @hgen k _ _ _ B _ _ _ _ hreg TT hF hFin hI P Q hP hQ' hPQ hSQ⟩)
    (fun P hP ⟨_, hSP⟩ => by
      obtain ⟨f, hf, hfall⟩ := @hspr k _ _ _ B _ _ _ _ hreg TT hF hFin hI P hP hSP
      exact ⟨f, hf, fun Q' hQ' hPQ' hfQ' => ⟨hQ', @hfall Q' hQ' hPQ' hfQ'⟩⟩)
    Q inferInstance ⟨inferInstance, hQ⟩
  exact ⟨g, hg, fun Q' hQ' hgQ' => (hall Q' hQ' hgQ').2⟩

theorem stronglyGoodStableUnderGeneralization_of_isOpen_isStronglyGood_locus (h8 : StronglyGoodLocusOpen.{u}) : StronglyGoodStableUnderGeneralization.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI P Q _ _ hPQ hQ
  obtain ⟨g, hg, hall⟩ := h8 k B hreg TT hF hFin hI Q hQ
  exact hall P fun hgP => hg (hPQ hgP)

theorem stronglyGoodSpreadsAlongClosure_of_isOpen_isStronglyGood_locus (h8 : StronglyGoodLocusOpen.{u}) : StronglyGoodSpreadsAlongClosure.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI P _ hP
  obtain ⟨g, hg, hall⟩ := h8 k B hreg TT hF hFin hI P hP
  exact ⟨g, hg, fun Q _ _ hgQ => hall Q hgQ⟩

theorem isOpen_isStronglyGood_locus_iff : StronglyGoodLocusOpen.{u} ↔ StronglyGoodStableUnderGeneralization.{u} ∧ StronglyGoodSpreadsAlongClosure.{u} :=
  ⟨fun h => ⟨stronglyGoodStableUnderGeneralization_of_isOpen_isStronglyGood_locus h, stronglyGoodSpreadsAlongClosure_of_isOpen_isStronglyGood_locus h⟩, fun h => isOpen_isStronglyGood_locus_of_generalization_spreads h.1 h.2⟩

end Foliation.AllRanks.Local.GoodLocus
