import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinationSubfield
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeAdjoinTranscendental
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
namespace Desingularization.LogResolution.PBasisDegree.PDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IntermediateField

universe u

variable (p : ℕ) [hp : Fact p.Prime]

theorem hasPDegree_of_finiteDimensional {K M : Type*} [Field K] [Field M] [CharP K p] [CharP M p] [Algebra K M]
    [FiniteDimensional K M] (e : ℕ) (h : HasPDegree p K e) : HasPDegree p M e := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨h1, h2⟩ := finrank_frobeniusFieldRange_of_isPBasis p t ht
  rw [Fintype.card_fin] at h2
  obtain ⟨h3, h4⟩ := finrank_frobeniusFieldRange_eq_of_finiteDimensional (K := K) (M := M) p e h2
  exact hasPDegree_of_finrank_eq_pow p e h4

theorem trdeg_adjoin_singleton_of_transcendental {K M : Type u} [Field K] [Field M] [Algebra K M] (x : M) (hx : Transcendental K x) :
    Algebra.trdeg K (IntermediateField.adjoin K {x}) = 1 := by
  classical
  set E := IntermediateField.adjoin K {x}
  apply le_antisymm
  · open scoped IntermediateField.algebraAdjoinAdjoin in
    have hadd := trdeg_add_eq K (Algebra.adjoin K ({x} : Set M)) (A := E)
    rw [(trdeg_eq_zero : Algebra.trdeg (Algebra.adjoin K ({x} : Set M)) E = 0), add_zero] at hadd
    rw [← hadd, ← Polynomial.trdeg_of_isDomain (R := K)]
    have hr : (Polynomial.aeval x).range = Algebra.adjoin K ({x} : Set M) :=
      (Algebra.adjoin_singleton_eq_range_aeval K x).symm
    exact trdeg_le_of_surjective ((Subalgebra.equivOfEq _ _ hr).toAlgHom.comp (Polynomial.aeval x).rangeRestrict)
      ((Subalgebra.equivOfEq _ _ hr).surjective.comp (Polynomial.aeval x).rangeRestrict_surjective)
  · have : Algebra.Transcendental K E := ⟨⟨⟨x, IntermediateField.mem_adjoin_simple_self K x⟩, fun h =>
      hx (by simpa using h.algHom (IntermediateField.val E))⟩⟩
    exact Cardinal.one_le_iff_pos.2 (trdeg_pos K E)

theorem exists_hasPDegree_adjoin_singleton_add_trdeg {K M : Type u} [Field K] [Field M] [CharP K p] [CharP M p] [Algebra K M] (y : M) (e : ℕ)
    (h : HasPDegree p K e) :
    ∃ d1 : ℕ, Algebra.trdeg K (IntermediateField.adjoin K {y}) = d1 ∧
      HasPDegree p (IntermediateField.adjoin K {y}) (e + d1) := by
  have : CharP (IntermediateField.adjoin K {y}) p :=
    charP_of_injective_algebraMap (algebraMap K (IntermediateField.adjoin K {y})).injective p
  by_cases hy : IsAlgebraic K y
  · have hi : IsIntegral K y := hy.isIntegral
    haveI : FiniteDimensional K (IntermediateField.adjoin K {y}) := IntermediateField.adjoin.finiteDimensional hi
    refine ⟨0, ?_, by simpa using hasPDegree_of_finiteDimensional p e h⟩
    simpa using (trdeg_eq_zero : Algebra.trdeg K (IntermediateField.adjoin K {y}) = 0)
  · exact ⟨1, by simpa using trdeg_adjoin_singleton_of_transcendental y hy, hasPDegree_adjoin_transcendental p y hy e h⟩

theorem hasPDegree_add_trdeg_of_adjoin_finset_eq_top (n : ℕ) : ∀ (K M : Type u) [Field K] [Field M] [CharP K p] [CharP M p] [Algebra K M]
    (s : Finset M), s.card = n → IntermediateField.adjoin K (s : Set M) = ⊤ →
    ∀ e d : ℕ, HasPDegree p K e → Algebra.trdeg K M = d → HasPDegree p M (e + d) := by
  induction n with
  | zero =>
    intro K M _ _ _ _ _ s hs htop e d he hd
    rw [Finset.card_eq_zero] at hs
    subst hs
    have hfd : FiniteDimensional K (⊤ : IntermediateField K M) := by
      rw [← htop]; exact IntermediateField.finiteDimensional_adjoin (by simp)
    have : FiniteDimensional K M := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    have : d = 0 := by
      have := (trdeg_eq_zero : Algebra.trdeg K M = 0)
      rw [hd] at this; exact_mod_cast this
    subst this
    simpa using hasPDegree_of_finiteDimensional p e he
  | succ n ih =>
    intro K M _ _ _ _ _ s hs htop e d he hd
    classical
    obtain ⟨y, hy⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨d1, hd1, he1⟩ := exists_hasPDegree_adjoin_singleton_add_trdeg p y e he
    set K1 := IntermediateField.adjoin K {y}
    have : CharP K1 p := charP_of_injective_algebraMap (algebraMap K K1).injective p
    have htop1 : IntermediateField.adjoin K1 ((s.erase y : Finset M) : Set M) = ⊤ := by
      apply IntermediateField.restrictScalars_injective K
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← htop]
      congr 1
      ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe]
      constructor
      · rintro (rfl | ⟨h, _⟩) <;> assumption
      · intro h; by_cases hz : z = y
        · exact Or.inl hz
        · exact Or.inr ⟨h, hz⟩
    have hadd := trdeg_add_eq K K1 (A := M)
    rw [hd1, hd] at hadd
    have hlt : Algebra.trdeg K1 M < Cardinal.aleph0 := by
      have : Algebra.trdeg K1 M ≤ d := by rw [← hadd]; exact le_add_self
      exact lt_of_le_of_lt this Cardinal.natCast_lt_aleph0
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hm] at hadd
    have hdm : d1 + m = d := by exact_mod_cast hadd
    have := ih K1 M (s.erase y) (by rw [Finset.card_erase_of_mem hy, hs]; rfl) htop1 (e + d1) m he1 hm
    rwa [add_assoc, hdm] at this

theorem pDegreeAddTrdeg : PDegreeAddTrdeg.{u} p := by
  intro k L _ _ _ _ _ _ e d he hd
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k L
  exact hasPDegree_add_trdeg_of_adjoin_finset_eq_top p s.card k L s rfl hs e d he hd

end Desingularization.LogResolution.PBasisDegree.PDegree
