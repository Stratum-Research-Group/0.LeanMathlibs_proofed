import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.RegularLocalizationHeight
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
namespace NagataCriterion

theorem isRegularLocalRing_of_isRegularLocalRing_quotient {A : Type*} [CommRing A] [IsNoetherianRing A] (P Q : Ideal A) [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q) (s : Finset A) (f : A) (hs : (↑s : Set A) ⊆ P) (hf : f ∉ Q)
    (hfs : ∀ a ∈ P, f * a ∈ Ideal.span (s : Set A)) (hP : IsRegularLocalRing (Localization.AtPrime P))
    (hcard : s.card ≤ (maximalIdeal (Localization.AtPrime P)).spanFinrank)
    (q : Ideal (A ⧸ P)) [q.IsPrime] (hq : q.comap (Ideal.Quotient.mk P) = Q)
    (hQ : IsRegularLocalRing (Localization.AtPrime q)) : IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  let B := Localization.AtPrime Q
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing Q.primeCompl B inferInstance
  have hdisj : Disjoint (Q.primeCompl : Set A) (P : Set A) :=
    Set.disjoint_left.2 fun a ha haP => ha (hPQ haP)
  let pB : Ideal B := P.map (algebraMap A B)
  have hpB : pB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl B P inferInstance hdisj
  let X : Finset B := s.image (algebraMap A B)
  have hXset : {r | r ∈ X.toList} = (X : Set B) := by ext; simp
  have hX : Ideal.ofList X.toList = pB := by
    have : Ideal.ofList X.toList = Ideal.span (X : Set B) := by
      rw [← hXset]
    rw [this]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
      exact Ideal.mem_map_of_mem _ (hs ha)
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have hu : IsUnit (algebraMap A B f) := IsLocalization.map_units B (⟨f, hf⟩ : Q.primeCompl)
      have h1 : algebraMap A B (f * a) ∈ Ideal.span (X : Set B) := by
        have := Ideal.mem_map_of_mem (algebraMap A B) (hfs a ha)
        rwa [Ideal.map_span, ← Finset.coe_image] at this
      rw [map_mul] at h1
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h1
  have hsub : Algebra.algebraMapSubmonoid (A ⧸ P) Q.primeCompl = q.primeCompl := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨b, hb, hba⟩
      rw [Ideal.mem_primeCompl_iff, ← hba]
      intro h
      apply hb
      rw [← hq]
      exact h
    · intro ha
      refine ⟨a, fun h => ha ?_, rfl⟩
      rw [← hq] at h
      exact h
  have : IsLocalization.AtPrime (B ⧸ pB) q := by
    have := (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ P) Q.primeCompl)
      (B ⧸ P.map (algebraMap A B)))
    rwa [hsub] at this
  have hregQ : IsRegularLocalRing (B ⧸ pB) := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (B ⧸ pB)).toRingEquiv
  have := hregQ.toIsLocalRing
  obtain ⟨T, hTfin, hTcard, hTeq⟩ := RegularLocalization.exists_finite_eq_span_union_of_ofList_le (maximalIdeal B) X.toList
    (hX ▸ le_maximalIdeal hpB.ne_top) (IsNoetherian.noetherian _)
  rw [hX, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at hTcard
  have hspan : (maximalIdeal B).spanFinrank ≤ T.ncard + X.card := by
    rw [hTeq, hXset]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (hTfin.union X.finite_toSet)).trans ?_
    refine (Set.ncard_union_le _ _).trans ?_
    rw [Set.ncard_coe_finset]
  have hA := hregQ.spanFinrank_maximalIdeal
  have hP' := hP.spanFinrank_maximalIdeal
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)] at hP'
  have hht : pB.height = P.height := IsLocalization.height_map_of_disjoint Q.primeCompl P hdisj
  have hdim := ringKrullDim_quotient_add_height_le pB
  have hle : T.ncard + X.card ≤ (maximalIdeal (B ⧸ pB)).spanFinrank +
      (maximalIdeal (Localization.AtPrime P)).spanFinrank :=
    add_le_add hTcard (Finset.card_image_le.trans hcard)
  have hle2 := hspan.trans hle
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc ((maximalIdeal B).spanFinrank : WithBot ℕ∞)
      ≤ (((maximalIdeal (B ⧸ pB)).spanFinrank + (maximalIdeal (Localization.AtPrime P)).spanFinrank : ℕ) :
          WithBot ℕ∞) := by exact_mod_cast hle2
    _ = ringKrullDim (B ⧸ pB) + (pB.height : WithBot ℕ∞) := by
        rw [Nat.cast_add, hA, hP', hht]
    _ ≤ ringKrullDim B := hdim

end NagataCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
