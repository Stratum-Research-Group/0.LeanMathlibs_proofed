import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

universe u

namespace LargeCharacteristic.Mixed

theorem evalZeroAway_ker {A : Type u} [CommRing A] (𝔭 : Ideal A) (a : ℕ) :
    RingHom.ker (MvPolynomial.eval₂Hom (Ideal.Quotient.mk 𝔭) (fun _ : Fin a => 0)) =
      Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) := by
  have hcomp : MvPolynomial.eval₂Hom (Ideal.Quotient.mk 𝔭) (fun _ : Fin a => 0) =
      (Ideal.Quotient.mk 𝔭).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp
  have hX : ∀ f : MvPolynomial (Fin a) A,
      f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) := by
    intro f
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_C,
        ← MvPolynomial.constantCoeff_eq, sub_self] at hm
      exact hm rfl
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h
      exact hm0 (Finsupp.ext fun i => by_contra fun hi => h ⟨i, hi⟩)
    exact ⟨i, Set.mem_univ _, hi⟩
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker, hcomp, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hf
    have hsplit : f = MvPolynomial.C (MvPolynomial.constantCoeff f) +
        (f - MvPolynomial.C (MvPolynomial.constantCoeff f)) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)) (Ideal.mem_sup_right (hX f))
  · rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le]
    refine ⟨fun r hr => ?_, ?_⟩
    · rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hr
    · rintro _ ⟨i, rfl⟩
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

theorem evalZeroAway_map_quotient {B : Type u} [CommRing B] (t : B) (P z : Ideal B) [P.IsPrime] [z.IsPrime]
    (hPz : P ≤ z) (htz : t ∉ z) :
    (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).IsPrime ∧
      (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).comap
        (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))) = z := by
  have hd : Disjoint (Submonoid.powers t : Set B) ↑z :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime t).mpr htz
  have hzc : (z.map (algebraMap B (Localization.Away t))).comap (algebraMap B (Localization.Away t)) = z :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t) (Localization.Away t) ‹_› hd
  have hPz' : P.map (algebraMap B (Localization.Away t)) ≤ z.map (algebraMap B (Localization.Away t)) :=
    Ideal.map_mono hPz
  have halg : algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) =
      (Ideal.Quotient.mk (P.map (algebraMap B (Localization.Away t)))).comp
        (algebraMap B (Localization.Away t)) :=
    IsScalarTower.algebraMap_eq _ _ _
  have hsurj := Ideal.Quotient.mk_surjective (I := P.map (algebraMap B (Localization.Away t)))
  have hz' : (z.map (algebraMap B (Localization.Away t))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) (Localization.Away t) z ‹_› hd
  rw [halg, ← Ideal.map_map]
  refine ⟨Ideal.map_isPrime_of_surjective hsurj (by rwa [Ideal.mk_ker]), ?_⟩
  rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr hPz', hzc]

theorem evalZeroAway_residueField_infinite {B : Type u} [CommRing B] (t : B) (P q : Ideal B) [P.IsPrime]
    [q.IsPrime] (hPq : P ≤ q) (htq : t ∉ q)
    (hinf : Infinite (IsLocalRing.ResidueField (Localization.AtPrime q)))
    [(q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).IsPrime] :
    Infinite (q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).ResidueField := by
  have hc := (evalZeroAway_map_quotient t P q hPq htq).2
  have : Infinite q.ResidueField := hinf
  exact Infinite.of_injective _ (Ideal.ResidueField.map q _ (algebraMap B _) hc.symm).injective

end LargeCharacteristic.Mixed

