import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.RegularLocalRingQuotientMap
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace SncGeneralization

theorem exists_isRegularParameterSystem_append_localization {O O' : Type u} [CommRing O] [CommRing O'] [IsRegularLocalRing O] [IsLocalRing O']
    [Algebra O O'] (q : Ideal O) [q.IsPrime] [IsLocalization.AtPrime O' q] {n : ℕ} {z : Fin n → O}
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n z) (K : Finset (Fin n)) (hK : ∀ k ∈ K, z k ∈ q) :
    IsRegularLocalRing O' ∧ ∃ (r : ℕ) (w : Fin r → O'), Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O' (K.card + r)
      (Fin.append (fun i => algebraMap O O' (z (K.equivFin.symm i))) w) := by
  classical
  haveI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing O
  have hreg' : IsRegularLocalRing O' := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) O').toRingEquiv
  refine ⟨hreg', ?_⟩
  obtain ⟨hIreg, hcount⟩ := isRegularLocalRing_quotient_span_spanFinrank_eq hz K
  have hIq : Ideal.span (z '' (K : Set (Fin n))) ≤ q :=
    Ideal.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact hK k hk)
  haveI := Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.RegularQuotient.isDomain_of_isRegularLocalRing (O ⧸ Ideal.span (z '' (K : Set (Fin n))))
  haveI hIp : (Ideal.span (z '' (K : Set (Fin n)))).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
  obtain ⟨_, -, hht⟩ := Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.RegularQuotient.exists_span_eq_and_le_height_of_spanFinrank_eq_add K.card O _ hcount
  haveI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing
    (O ⧸ Ideal.span (z '' (K : Set (Fin n))))
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hIq
  haveI hJreg : IsRegularLocalRing (O' ⧸ (Ideal.span (z '' (K : Set (Fin n)))).map (algebraMap O O')) :=
    isRegularLocalRing_quotient_map_of_localization q _ hIq inferInstance
  haveI := Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.RegularQuotient.isDomain_of_isRegularLocalRing
    (O' ⧸ (Ideal.span (z '' (K : Set (Fin n)))).map (algebraMap O O'))
  haveI hJp : ((Ideal.span (z '' (K : Set (Fin n)))).map (algebraMap O O')).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
  have hJh : ((Ideal.span (z '' (K : Set (Fin n)))).map (algebraMap O O')).height =
      (Ideal.span (z '' (K : Set (Fin n)))).height :=
    IsLocalization.height_map_of_disjoint q.primeCompl _ (Set.disjoint_left.2 fun a ha ha' => ha (hIq ha'))
  have hle := height_add_ringKrullDim_quotient_le ((Ideal.span (z '' (K : Set (Fin n)))).map (algebraMap O O'))
  obtain ⟨r, w, hr, hm⟩ := exists_maximalIdeal_eq_sup_span_of_isRegularLocalRing ((Ideal.span (z '' (K : Set (Fin n)))).map (algebraMap O O'))
  set x : Fin K.card → O' := fun i => algebraMap O O' (z (K.equivFin.symm i)) with hxdef
  have hx : Set.range x = algebraMap O O' '' (z '' (K : Set (Fin n))) := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨_, (K.equivFin.symm i).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨K.equivFin ⟨k, hk⟩, by simp [hxdef]⟩
  have hrange : Set.range (Fin.append x w) = Set.range x ∪ Set.range w := by
    ext y; constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simp⟩
      | right i => exact Or.inr ⟨i, by simp⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd r i, by simp⟩
      · exact ⟨Fin.natAdd _ i, by simp⟩
  have hspan : Ideal.span (Set.range (Fin.append x w)) = maximalIdeal O' := by
    rw [hrange, Ideal.span_union, hx, ← Ideal.map_span, hm]
  refine ⟨r, w, hspan, ?_⟩
  have hsp : (maximalIdeal O').spanFinrank ≤ K.card + r := by
    rw [← hspan]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans
      (le_of_eq (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]))
  have hdimO' : ringKrullDim O' = (maximalIdeal O').spanFinrank :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
  have h4 : ((K.card : ℕ∞) : WithBot ℕ∞) + (r : WithBot ℕ∞) ≤ ringKrullDim O' := by
    refine le_trans ?_ hle
    rw [hr]
    gcongr
    exact hJh ▸ hht
  rw [hdimO'] at h4 ⊢
  have h5 : K.card + r ≤ (maximalIdeal O').spanFinrank := by exact_mod_cast h4
  exact_mod_cast (by omega : K.card + r = (maximalIdeal O').spanFinrank)

theorem map_span_prod_pow_localization_eq_append {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] (q : Ideal O) [q.IsPrime]
    [IsLocalization.AtPrime O' q] {n : ℕ} (z : Fin n → O) (K : Finset (Fin n)) (hK : ∀ k, k ∉ K → z k ∉ q)
    {r : ℕ} (w : Fin r → O') (b : Fin n → ℕ) :
    (Ideal.span {∏ k, z k ^ b k}).map (algebraMap O O') =
      Ideal.span {∏ k, (Fin.append (fun i => algebraMap O O' (z (K.equivFin.symm i))) w) k ^
        (Fin.append (fun i => b (K.equivFin.symm i)) (0 : Fin r → ℕ)) k} := by
  classical
  rw [Ideal.map_span, Set.image_singleton, map_prod, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
    map_pow]
  rw [← Finset.prod_mul_prod_compl K]
  have hu : IsUnit (∏ k ∈ Kᶜ, algebraMap O O' (z k) ^ b k) := by
    refine IsUnit.prod_iff.2 fun k hk => IsUnit.pow _ ?_
    exact IsLocalization.map_units O' (⟨z k, hK k (Finset.mem_compl.1 hk)⟩ : q.primeCompl)
  have hK' : ∏ k ∈ K, algebraMap O O' (z k) ^ b k =
      ∏ i : Fin K.card, algebraMap O O' (z (K.equivFin.symm i)) ^ b (K.equivFin.symm i) := by
    rw [← Finset.prod_coe_sort K, ← Equiv.prod_comp K.equivFin.symm]
  rw [hK', Ideal.span_singleton_mul_right_unit hu]

end SncGeneralization

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncGeneralization in
theorem isSncIdealFamilyLocalization : IsSncIdealFamilyLocalization.{u} := by
  intro O O' _ _ _ _ _ q _ _ P ι H hS
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := hS
  set K : Finset (Fin n) := Finset.univ.filter (fun k => z k ∈ q) with hKdef
  obtain ⟨hreg', r, w, hz'⟩ := exists_isRegularParameterSystem_append_localization (O' := O') q hz K (fun k hk => (Finset.mem_filter.1 hk).2)
  have hKc : ∀ k, k ∉ K → z k ∉ q := fun k hk hq => hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)
  have he : Function.Injective (fun i : Fin K.card => (K.equivFin.symm i : Fin n)) :=
    fun i i' h => K.equivFin.symm.injective (Subtype.ext h)
  refine ⟨hreg', K.card + r, Fin.append (fun i => algebraMap O O' (z (K.equivFin.symm i))) w,
    Fin.append (fun i => b (K.equivFin.symm i)) 0, fun j => Fin.append (fun i => a j (K.equivFin.symm i)) 0,
    hz', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP]; exact map_span_prod_pow_localization_eq_append q z K hKc w b
  · intro j; show Ideal.map _ (H j) = _; rw [hH j]; exact map_span_prod_pow_localization_eq_append q z K hKc w (a j)
  · intro j k
    induction k using Fin.addCases with
    | left i => simpa using h1 j (K.equivFin.symm i)
    | right i => simp
  · intro j k k'
    induction k using Fin.addCases with
    | left i =>
      induction k' using Fin.addCases with
      | left i' =>
        intro hb hb' ha ha'
        simp only [Fin.append_left] at hb hb' ha ha'
        rw [he (h2 j _ _ hb hb' ha ha')]
      | right i' => intro _ _ _ ha'; simp at ha'
    | right i => intro _ _ ha; simp at ha
  · intro j j' k
    induction k using Fin.addCases with
    | left i =>
      intro hb ha ha'
      simp only [Fin.append_left] at hb ha ha'
      exact h3 j j' _ hb ha ha'
    | right i => intro _ ha; simp at ha

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
