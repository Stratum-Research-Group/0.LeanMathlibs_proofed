import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonunitFaceSums
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
universe u

theorem mem_sup_span_singleton_iff {T : Type*} [CommRing T] (J : Ideal T) (c y : T) :
    y ∈ J ⊔ Ideal.span {c} ↔ ∃ j ∈ J, ∃ s, y = j + c * s := by
  constructor
  · intro h
    obtain ⟨j, hj, w, hw, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    exact ⟨j, hj, a, by ring⟩
  · rintro ⟨j, hj, s, rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨j, hj, c * s, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c), rfl⟩

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [hz : z.IsPrime] {FF : S}

theorem monomial_localizationQuotient (q : Q) : monomial k Q (LocalizationQuotient z FF) q = algebraMap (LocalizationAt z) (LocalizationQuotient z FF) (monomial k Q (LocalizationAt z) q) := by
  unfold monomial; exact IsScalarTower.algebraMap_apply _ _ _ _

theorem monomialIdeal_localizationQuotient_eq_map (E : Set (Fin r → ℤ)) :
    monomialIdeal k Q (LocalizationQuotient z FF) E = (monomialIdeal k Q (LocalizationAt z) E).map (algebraMap (LocalizationAt z) (LocalizationQuotient z FF)) := by
  rw [monomialIdeal_eq_map k Q (T := LocalizationQuotient z FF), monomialIdeal_eq_map k Q (T := LocalizationAt z), Ideal.map_map, ← IsScalarTower.algebraMap_eq]

theorem algebraMap_mem_monomialIdeal_iff (E : Set (Fin r → ℤ)) (y : LocalizationAt z) :
    algebraMap (LocalizationAt z) (LocalizationQuotient z FF) y ∈ monomialIdeal k Q (LocalizationQuotient z FF) E ↔
      y ∈ monomialIdeal k Q (LocalizationAt z) E ⊔ Ideal.span {algebraMap S (LocalizationAt z) FF} := by
  rw [monomialIdeal_localizationQuotient_eq_map, Ideal.Quotient.algebraMap_eq, Ideal.mem_quotient_iff_mem_sup]

theorem exists_algebraMap_eq (f : LocalizationQuotient z FF) : ∃ y : LocalizationAt z, algebraMap (LocalizationAt z) (LocalizationQuotient z FF) y = f := by
  rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective f

def classModUnitFace (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type u) [CommRing S]
    [Algebra (AddMonoidAlgebra k Q) S] (z : Ideal S) (x0 : Fin r → ℤ) : Set (Fin r → ℤ) :=
  {a | a ∈ Q ∧ ∃ f1 ∈ unitFace k Q S z, ∃ f2 ∈ unitFace k Q S z, a + f1 = x0 + f2}

theorem monomialIdeal_classModUnitFace_le_span_monomial (x0 : Q) :
    monomialIdeal k Q (LocalizationAt z) (classModUnitFace k Q S z x0) ≤ Ideal.span {monomial k Q (LocalizationAt z) x0} := by
  refine Ideal.span_le.mpr ?_
  rintro g ⟨q, ⟨hqQ, f1, hf1, f2, hf2, he⟩, rfl⟩
  have e : monomial k Q (LocalizationAt z) q * monomial k Q (LocalizationAt z) ⟨f1, unitFace_subset hf1⟩ =
      monomial k Q (LocalizationAt z) x0 * monomial k Q (LocalizationAt z) ⟨f2, unitFace_subset hf2⟩ := by
    rw [monomial_mul, monomial_mul]; congr 1; exact Subtype.ext he
  refine (Ideal.mul_unit_mem_iff_mem _ (isUnit_monomial_of_mem_unitFace ⟨f1, unitFace_subset hf1⟩ hf1)).mp ?_
  rw [e]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem isMonoidIdeal_saturationModUnitFace_union_class {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (x0 : Q)
    (hup : ∀ b ∈ nonUnitExponents k Q S z, (x0 : Fin r → ℤ) + b ∈ saturationModUnitFace k Q S z E) :
    IsMonoidIdeal Q (saturationModUnitFace k Q S z E ∪ classModUnitFace k Q S z x0) := by
  have hE1 := isMonoidIdeal_saturationModUnitFace (k := k) (S := S) (z := z) hE
  refine ⟨Set.union_subset hE1.1 (fun a ha => ha.1), ?_⟩
  intro a ha b hb
  rcases ha with ha | ⟨haQ, f1, hf1, f2, hf2, he⟩
  · exact Or.inl (hE1.2 a ha b hb)
  by_cases hbF : b ∈ unitFace k Q S z
  · exact Or.inr ⟨Q.add_mem haQ hb, f1, hf1, f2 + b, add_mem_unitFace hf2 hbF, by linear_combination he⟩
  · left
    have h3 := hE1.2 _ (hup b ⟨hb, hbF⟩) f2 (unitFace_subset hf2)
    refine mem_saturationModUnitFace_of_add_mem (Q.add_mem haQ hb) hf1 ?_
    have e : a + b + f1 = x0 + b + f2 := by linear_combination he
    rw [e]; exact h3

theorem monomial_mem_monomialIdeal_iff (H : FlatToricBoundaryHypotheses k Q p S z FF) (E : Set (Fin r → ℤ)) (hE : IsMonoidIdeal Q E) (q : Q) :
    monomial k Q (LocalizationQuotient z FF) q ∈ monomialIdeal k Q (LocalizationQuotient z FF) E ↔ ∃ f ∈ unitFace k Q S z, (q : Fin r → ℤ) + f ∈ E := by
  have := H.flat
  constructor
  swap
  · rintro ⟨f, hf, hqf⟩
    have hfQ := unitFace_subset hf
    have h1 : monomial k Q (LocalizationQuotient z FF) q * monomial k Q (LocalizationQuotient z FF) ⟨f, hfQ⟩ ∈ monomialIdeal k Q (LocalizationQuotient z FF) E := by
      rw [monomial_mul]; exact monomial_mem_monomialIdeal k Q _ hqf
    have hu : IsUnit (monomial k Q (LocalizationQuotient z FF) ⟨f, hfQ⟩) := by
      rw [monomial_localizationQuotient]; exact (isUnit_monomial_of_mem_unitFace _ hf).map _
    exact (Ideal.mul_unit_mem_iff_mem _ hu).mp h1
  · intro hmem
    by_contra hno
    push Not at hno
    rw [monomial_localizationQuotient, algebraMap_mem_monomialIdeal_iff, mem_sup_span_singleton_iff] at hmem
    obtain ⟨m, hm, s, hms⟩ := hmem
    set U : Set (Fin r → ℤ) :=
      {a | ∃ b ∈ nonUnitExponents k Q S z, ∃ c ∈ Q, a = (q : Fin r → ℤ) + b + c} with hUdef
    have hU : IsMonoidIdeal Q U := by
      refine ⟨?_, ?_⟩
      · rintro a ⟨b, hb, c, hc, rfl⟩; exact Q.add_mem (Q.add_mem q.2 hb.1) hc
      · rintro a ⟨b', hb', c, hc, rfl⟩ d hd
        exact ⟨b', hb', c + d, Q.add_mem hc hd, by abel⟩
    have hEU := isMonoidIdeal_union Q hE hU
    set G := saturationModUnitFace k Q S z (E ∪ U) with hGdef
    have hG : IsMonoidIdeal Q G := isMonoidIdeal_saturationModUnitFace hEU
    have hup : ∀ b ∈ nonUnitExponents k Q S z, (q : Fin r → ℤ) + b ∈ G :=
      fun b hb => subset_saturationModUnitFace hEU (Or.inr ⟨b, hb, 0, Q.zero_mem, by simp⟩)
    have hqG : ∀ f ∈ unitFace k Q S z, (q : Fin r → ℤ) + f ∉ G := by
      intro f hf hG'
      obtain ⟨-, f', hf', hin⟩ := hG'
      rcases hin with hE1 | ⟨b, hb, c, hc, heq⟩
      · exact hno (f + f') (add_mem_unitFace hf hf') (by rwa [add_assoc] at hE1)
      · have e : b + c = f + f' := by linear_combination -heq
        exact hb.2 (mem_unitFace_of_add_mem_left hb.1 hc (by rw [e]; exact add_mem_unitFace hf hf'))
    have hGC := isMonoidIdeal_saturationModUnitFace_union_class hEU q hup
    have hmG : m ∈ monomialIdeal k Q (LocalizationAt z) G := monomialIdeal_mono k Q (fun a ha => subset_saturationModUnitFace hEU (Or.inl ha)) hm
    have hs1 : algebraMap S (LocalizationAt z) FF * s ∈ monomialIdeal k Q (LocalizationAt z) (G ∪ classModUnitFace k Q S z q) := by
      have e : algebraMap S (LocalizationAt z) FF * s = monomial k Q (LocalizationAt z) q - m := by linear_combination -hms
      rw [e]
      exact sub_mem (monomialIdeal_mono k Q Set.subset_union_right
        (monomial_mem_monomialIdeal k Q q ⟨q.2, 0, zero_mem_unitFace, 0, zero_mem_unitFace, rfl⟩))
        (monomialIdeal_mono k Q Set.subset_union_left hmG)
    have hs2 := mem_monomialIdeal_of_mul_mem H _ hGC s hs1
    rw [monomialIdeal_union] at hs2
    obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.mp hs2
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (monomialIdeal_classModUnitFace_le_span_monomial q hw)
    have h1 : monomial k Q (LocalizationAt z) q * (1 - algebraMap S (LocalizationAt z) FF * t) ∈ monomialIdeal k Q (LocalizationAt z) G := by
      have e : monomial k Q (LocalizationAt z) q * (1 - algebraMap S (LocalizationAt z) FF * t) =
          m + algebraMap S (LocalizationAt z) FF * g := by
        linear_combination hms
      rw [e]; exact add_mem hmG (Ideal.mul_mem_left _ _ hg)
    have h2 := mem_monomialIdeal_shift_of_monomial_mul_mem_of_flat k Q hG q _ h1
    have h3 : 1 - algebraMap S (LocalizationAt z) FF * t ∈ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) :=
      monomialIdeal_mono k Q (E := {b | b ∈ Q ∧ (q : Fin r → ℤ) + b ∈ G}) (fun b hb =>
        (⟨hb.1, fun hbF => hqG b hbF hb.2⟩ : b ∈ nonUnitExponents k Q S z)) h2
    have h4 : (1 : LocalizationAt z) ∈ Ideal.span {const k Q (LocalizationAt z) p} ⊔ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) := by
      have e : (1 : LocalizationAt z) = const k Q (LocalizationAt z) p * t + ((1 - algebraMap S (LocalizationAt z) FF * t) +
          (algebraMap S (LocalizationAt z) FF - const k Q (LocalizationAt z) p) * t) := by ring
      rw [e]
      exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (add_mem h3 (Ideal.mul_mem_right _ _ (algebraMap_sub_const_mem_monomialIdeal_nonUnitExponents H))))
    have := H.dom0
    have h5 : Ideal.Quotient.mk _ (1 : LocalizationAt z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h4
    rw [map_one] at h5
    exact one_ne_zero h5

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
