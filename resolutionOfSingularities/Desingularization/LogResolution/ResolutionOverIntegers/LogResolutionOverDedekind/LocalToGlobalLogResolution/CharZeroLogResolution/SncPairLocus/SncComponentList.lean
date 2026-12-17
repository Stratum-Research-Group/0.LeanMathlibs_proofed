import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsFamilyAtOfNormalCrossingsAt
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization

namespace StalkVanishingIdeal

noncomputable abbrev stalkVanishingIdeal {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (x : X) : Ideal (X.presheaf.stalk x) :=
  stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x

theorem stalkVanishingIdeal_eq_top_of_not_mem {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (x : X) (hx : x ∉ T) : stalkVanishingIdeal T x = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memStalkVanishingIdealIff X T x 1).2 fun t h ht => absurd (h.mem_closed T.isClosed ht) hx

theorem subset_of_stalkVanishingIdeal_le {X : Scheme.{u}} (T T' : TopologicalSpace.Closeds X) (hT : IsIrreducible (T : Set X)) (x : X)
    (hx : x ∈ T) (hle : stalkVanishingIdeal T' x ≤ stalkVanishingIdeal T x) : (T : Set X) ⊆ T' := by
  have hη : IsGenericPoint hT.genericPoint (T : Set X) := by
    have := hT.isGenericPoint_genericPoint_closure
    rwa [T.isClosed.closure_eq] at this
  have h : hT.genericPoint ⤳ x := hη.specializes hx
  have hmem : hT.genericPoint ∈ T' := by
    rw [mem_closed_iff_stalk_vanishingIdeal_le X T' x _ h, ← stalk_vanishingIdeal_eq_generalization_prime X T _ x hη h]
    exact hle
  rw [← hη.def]
  exact T'.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hmem)

theorem mem_iff_mem_generalizationPrime {X : Scheme.{u}} {Bd : Set X} {x : X} {f : X.presheaf.stalk x}
    (hD : ∀ (x' : X) (h : x' ⤳ x), x' ∉ Bd ↔ IsUnit (X.presheaf.stalkSpecializes h f)) (t : X) (h : t ⤳ x) :
    t ∈ Bd ↔ f ∈ generalizationPrime h := by
  rw [← not_iff_not, hD t h, generalizationPrime, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem exists_stalkVanishingIdeal_eq_span_parameter {X : Scheme.{u}} {Bd : Set X} {q : ℕ} {V : Fin q → TopologicalSpace.Closeds X} (hV : IsIrreducibleComponentList Bd V) {x : X}
    [IsRegularLocalRing (X.presheaf.stalk x)] {m : ℕ} {z : Fin m → X.presheaf.stalk x} {S : Finset (Fin m)}
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (X.presheaf.stalk x) m z)
    (hD : ∀ (x' : X) (h : x' ⤳ x), x' ∉ Bd ↔ IsUnit (X.presheaf.stalkSpecializes h (∏ i ∈ S, z i)))
    (j : Fin q) (hx : x ∈ V j) : ∃ k, stalkVanishingIdeal (V j) x = Ideal.span {z k} := by
  obtain ⟨hirr, hU, hinc⟩ := hV
  have hη : IsGenericPoint (hirr j).genericPoint (V j : Set X) := by
    have := (hirr j).isGenericPoint_genericPoint_closure
    rwa [(V j).isClosed.closure_eq] at this
  have h : (hirr j).genericPoint ⤳ x := hη.specializes hx
  have hI : stalkVanishingIdeal (V j) x = generalizationPrime h := stalk_vanishingIdeal_eq_generalization_prime X (V j) _ x hη h
  have hpr : (generalizationPrime h).IsPrime := Ideal.comap_isPrime _ _
  have hηB : (hirr j).genericPoint ∈ Bd := by
    rw [← hU]
    exact Set.mem_iUnion.2 ⟨j, hη.mem⟩
  obtain ⟨k, hkS, hk⟩ := (hpr.prod_mem_iff).1 ((mem_iff_mem_generalizationPrime hD _ h).1 hηB)
  refine ⟨k, ?_⟩
  have hzk : Prime (z k) := GlobalToLocalStrictNormalCrossings.prime_of_isRegularParameterSystem z hz k
  have hP : (Ideal.span {z k}).IsPrime := (Ideal.span_singleton_prime hzk.ne_zero).2 hzk
  obtain ⟨t, ht, e⟩ := generalization_prime_surjective X x _ hP
  have htB : t ∈ Bd := by
    rw [mem_iff_mem_generalizationPrime hD t ht, e]
    exact Ideal.mem_span_singleton.2 (Finset.dvd_prod_of_mem z hkS)
  rw [← hU] at htB
  obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 htB
  have h1 : stalkVanishingIdeal (V j') x ≤ Ideal.span {z k} := by
    rw [← e]
    exact (mem_closed_iff_stalk_vanishingIdeal_le X (V j') x t ht).1 hj'
  have h2 : Ideal.span {z k} ≤ stalkVanishingIdeal (V j) x := by
    rw [hI, Ideal.span_singleton_le_iff_mem]
    exact hk
  have hjj : j = j' := hinc j j' (subset_of_stalkVanishingIdeal_le (V j) (V j') (hirr j) x hx (h1.trans h2))
  subst hjj
  exact le_antisymm h1 h2

end StalkVanishingIdeal

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal in
open Classical in
theorem sncComponentsOfSimpleNormalCrossingsAt : SncComponentsOfSimpleNormalCrossingsAt.{u} := by
  intro X _ Bd q V hV x hs
  obtain ⟨hreg, m, z, S, hspan, hdim, hD⟩ := hs
  have hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (X.presheaf.stalk x) m z := ⟨hspan, hdim.symm⟩
  have hex : ∀ j : Fin q, x ∈ V j → ∃ k, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal.stalkVanishingIdeal (V j) x = Ideal.span {z k} := fun j hx => Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal.exists_stalkVanishingIdeal_eq_span_parameter hV hz hD j hx
  choose kk hkk using hex
  refine ⟨hreg, m, z, fun _ => 0,
    Sum.elim (fun j k => if hx : x ∈ V j then (if kk j hx = k then 1 else 0) else 0) (fun _ _ => 0), hz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StalkIdealGerm.stalkIdeal_eq_map_germ ⊤ (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StalkIdealGerm.exists_affineOpen_mem X x).choose x
      (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StalkIdealGerm.exists_affineOpen_mem X x).choose_spec]
    simp [Ideal.map_top]
  · rintro (j | e)
    · by_cases hx : x ∈ V j
      · simpa [hx, Finset.prod_pow_boole] using hkk j hx
      · simpa [hx] using Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal.stalkVanishingIdeal_eq_top_of_not_mem (V j) x hx
    · exact absurd e.2 (by simp)
  · rintro (j | e) k -
    · simp only [Sum.elim_inl]
      split_ifs <;> simp
    · simp
  · rintro (j | e) k k' - - h1 h2
    · simp only [Sum.elim_inl] at h1 h2
      by_cases hx : x ∈ V j
      · simp only [hx, dite_true, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
        exact h1.symm.trans h2
      · simp [hx] at h1
    · simp at h1
  · rintro (j | e) (j' | e') k - h1 h2
    · simp only [Sum.elim_inl] at h1 h2
      by_cases hx : x ∈ V j
      · by_cases hx' : x ∈ V j'
        · simp only [hx, hx', dite_true, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
          have he : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal.stalkVanishingIdeal (V j) x = Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal.stalkVanishingIdeal (V j') x := by rw [hkk j hx, hkk j' hx', h1, h2]
          rw [hV.2.2 j j' (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal.subset_of_stalkVanishingIdeal_le (V j) (V j') (hV.1 j) x hx he.ge)]
        · simp [hx'] at h2
      · simp [hx] at h1
    · simp at h2
    · simp at h1
    · simp at h1

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
