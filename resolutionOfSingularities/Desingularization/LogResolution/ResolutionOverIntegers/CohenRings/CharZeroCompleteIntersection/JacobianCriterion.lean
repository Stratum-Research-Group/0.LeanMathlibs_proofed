import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.CotangentImage
open IsLocalRing Module Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.RegularLocalRingCotangent
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.JacobianCriterion

theorem le_finrank_cotangentImageOfIdeal {P : Type u} [CommRing P] [IsLocalRing P] [IsNoetherianRing P] (J : Ideal P) {n : ℕ}
    (f : Fin n → maximalIdeal P) (hf : ∀ i, (f i : P) ∈ J)
    (hl : LinearIndependent (ResidueField P) fun i => (maximalIdeal P).toCotangent (f i)) :
    n ≤ finrank (ResidueField P) (cotangentImageOfIdeal J) := by
  let g : Fin n → cotangentImageOfIdeal J := fun i => ⟨_, Submodule.subset_span ⟨f i, hf i, rfl⟩⟩
  have : LinearIndependent (ResidueField P) g := LinearIndependent.of_comp (cotangentImageOfIdeal J).subtype hl
  simpa using this.fintype_card_le_finrank

theorem isRegularLocalRing_quotient_span_of_linearIndependent {P : Type u} [CommRing P] [IsRegularLocalRing P] {n : ℕ} (f : Fin n → maximalIdeal P)
    (hl : LinearIndependent (ResidueField P) fun i => (maximalIdeal P).toCotangent (f i)) :
    IsRegularLocalRing (P ⧸ Ideal.span (Set.range fun i => (f i : P))) := by
  set J := Ideal.span (Set.range fun i => (f i : P)) with hJ
  have hJm : J ≤ maximalIdeal P := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (f i).2)
  have : Nontrivial (P ⧸ J) := nontrivial_quotient_of_le_maximalIdeal J hJm
  have : IsLocalRing (P ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have h1 := spanFinrank_quotient_add_finrank_cotangentImage_eq J hJm
  have h2 := le_finrank_cotangentImageOfIdeal J f (fun i => Ideal.subset_span ⟨i, rfl⟩) hl
  have h3 := (IsRegularLocalRing.iff_finrank_cotangentSpace P).1 inferInstance
  have h4 := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
    (by rw [ringJacobson_eq_maximalIdeal]; exact hJm)
  have h5 : J.spanFinrank ≤ n := spanFinrank_span_range_le _
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  obtain ⟨d, hd, -⟩ := exists_nat_of_ringKrullDim_le (ringKrullDim_le_spanFinrank_maximalIdeal (P ⧸ J))
  rw [← h3, hd] at h4
  rw [hd]
  have h6 : finrank (ResidueField P) (CotangentSpace P) ≤ d + J.spanFinrank := by exact_mod_cast h4
  exact_mod_cast (by omega : (maximalIdeal (P ⧸ J)).spanFinrank ≤ d)

section
variable {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) (hφ : Function.Surjective φ) (Q : Ideal B) [Q.IsPrime]
include hφ in
theorem localRingHom_surjective : Function.Surjective (Localization.localRingHom (Q.comap φ) Q φ rfl) := by
  intro y
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
  obtain ⟨a, rfl⟩ := hφ b
  obtain ⟨c, hc⟩ := hφ s
  refine ⟨IsLocalization.mk' _ a (⟨c, fun h => s.2 (hc ▸ h)⟩ : (Q.comap φ).primeCompl), ?_⟩
  rw [Localization.localRingHom_mk']
  congr 1
  exact Subtype.ext hc

include hφ in
theorem ker_localRingHom : RingHom.ker (Localization.localRingHom (Q.comap φ) Q φ rfl) =
    (RingHom.ker φ).map (algebraMap R (Localization.AtPrime (Q.comap φ))) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
  · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Q.comap φ).primeCompl x
    rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨t, ht⟩ := hx
    obtain ⟨c, hc⟩ := hφ t
    have hcq : c ∈ (Q.comap φ).primeCompl := fun h => t.2 (hc ▸ h)
    have h1 : c * a ∈ RingHom.ker φ := by rw [RingHom.mem_ker, map_mul, hc]; exact ht
    have h2 := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime (Q.comap φ))) h1
    rw [map_mul, Ideal.unit_mul_mem_iff_mem _
      (IsLocalization.map_units _ (⟨c, hcq⟩ : (Q.comap φ).primeCompl))] at h2
    dsimp only
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ h2
  · rw [Ideal.mem_comap, RingHom.mem_ker, Localization.localRingHom_to_map, (RingHom.mem_ker).1 ha, map_zero]

noncomputable def localizationQuotientKerEquiv : (Localization.AtPrime (Q.comap φ) ⧸
    (RingHom.ker φ).map (algebraMap R (Localization.AtPrime (Q.comap φ)))) ≃+* Localization.AtPrime Q :=
  (Ideal.quotEquivOfEq (ker_localRingHom φ hφ Q).symm).trans (RingHom.quotientKerEquivOfSurjective (localRingHom_surjective φ hφ Q))
end

theorem apply_mem_of_mem_sq {R : Type u} [CommRing R] (d : IntDerivation R) (q : Ideal R) {x : R} (hx : x ∈ q ^ 2) : d.1 x ∈ q := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
  · rw [d.2]; exact q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hb)
  · rw [map_add]; exact q.add_mem ha hb

theorem linearIndependent_toCotangent_of_jacobianDet_not_mem {R : Type u} [CommRing R] (q : Ideal R) [q.IsPrime] {l : ℕ} (F : Fin l → R) (D : Fin l → IntDerivation R)
    (hF : ∀ i, F i ∈ q) (hj : jacobianDet D F ∉ q) (f : Fin l → maximalIdeal (Localization.AtPrime q))
    (hf : ∀ i, (f i : Localization.AtPrime q) = algebraMap R _ (F i)) :
    LinearIndependent (ResidueField (Localization.AtPrime q)) fun i => (maximalIdeal _).toCotangent (f i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  choose c' hc' using fun i => residue_surjective (c i)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl c'
  choose a ha using hs
  have h1 : (∑ i, c' i * f i : Localization.AtPrime q) ∈ maximalIdeal _ ^ 2 := by
    have : (maximalIdeal _).toCotangent (∑ i, c' i • f i) = 0 := by
      rw [map_sum, ← hc]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hc']; rfl
    rw [Ideal.toCotangent_eq_zero] at this
    simpa using this
  have h2 : algebraMap R (Localization.AtPrime q) (∑ i, a i * F i) ∈ (q ^ 2).map (algebraMap R _) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have := Ideal.mul_mem_left _ (algebraMap R _ (s : R)) h1
    convert this using 1
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ha, hf, Algebra.smul_def, mul_assoc]
  obtain ⟨t, htq, ht⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl _ _ _).1 h2
  have h3 : ∀ j, ∑ i, a i * (D j).1 (F i) ∈ q := fun j => by
    have h4 := apply_mem_of_mem_sq (D j) q ht
    rw [(D j).2, map_sum] at h4
    have h5 : ∑ i, a i * F i ∈ q := q.sum_mem fun i _ => q.mul_mem_left _ (hF i)
    have h6 := ((inferInstance : q.IsPrime).mem_or_mem
      ((q.add_mem_iff_left (q.mul_mem_right _ h5)).1 h4)).resolve_left htq
    simp only [(D j).2, Finset.sum_add_distrib] at h6
    exact (q.add_mem_iff_left (q.sum_mem fun i _ => q.mul_mem_right _ (hF i))).1 h6
  intro i
  have h7 : a i ∈ q := by
    let M : Matrix (Fin l) (Fin l) R := Matrix.of fun i j => (D j).1 (F i)
    have h8 : Matrix.vecMul (Matrix.vecMul a M) M.adjugate = M.det • a := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate]; ext k; simp [Matrix.vecMul_smul]
    have h9 : (M.det • a) i ∈ q := by
      rw [← h8]
      change ∑ j, (∑ k, a k * (D j).1 (F k)) * M.adjugate j i ∈ q
      exact q.sum_mem fun j _ => q.mul_mem_right _ (h3 j)
    exact ((inferInstance : q.IsPrime).mem_or_mem h9).resolve_left hj
  have h10 : algebraMap R (Localization.AtPrime q) s * c' i ∈ maximalIdeal _ := by
    rw [← Algebra.smul_def, ← ha]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 h7
  rw [Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ s)] at h10
  rw [← hc']; exact (residue_eq_zero_iff _).2 h10

theorem jacobianCriterionRegular : JacobianCriterionRegular.{u} := by
  intro R B _ _ _ φ hφ Q _ hreg hE
  set q := Q.comap φ
  have hkq : RingHom.ker φ ≤ q := fun x hx => by
    change φ x ∈ Q; rw [(RingHom.mem_ker).1 hx]; exact Q.zero_mem
  obtain ⟨x, ⟨l, F, D, h, hF, hh, rfl⟩, hx⟩ := Set.not_subset.1 (fun hs => hE (Ideal.span_le.2 hs))
  have hhq : h ∉ q := fun h' => hx (q.mul_mem_right _ h')
  have hjq : jacobianDet D F ∉ q := fun h' => hx (q.mul_mem_left _ h')
  let f : Fin l → maximalIdeal (Localization.AtPrime q) := fun i =>
    ⟨algebraMap R _ (F i), (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 (hkq (hF i))⟩
  have h1 := isRegularLocalRing_quotient_span_of_linearIndependent f (linearIndependent_toCotangent_of_jacobianDet_not_mem q F D (fun i => hkq (hF i)) hjq f fun _ => rfl)
  have h2 : Ideal.span (Set.range fun i => (f i : Localization.AtPrime q)) =
      (RingHom.ker φ).map (algebraMap R _) := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.map_le_iff_le_comap.2 fun g hg => ?_)
    · rintro _ ⟨i, rfl⟩; exact Ideal.mem_map_of_mem _ (hF i)
    · have := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime q)) (hh g hg)
      rw [map_mul, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (⟨h, hhq⟩ : q.primeCompl)),
        Ideal.map_span, ← Set.range_comp] at this
      exact this
  rw [h2] at h1
  exact IsRegularLocalRing.of_ringEquiv (localizationQuotientKerEquiv φ hφ Q)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.JacobianCriterion
