import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialIdealFlat
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [hz : z.IsPrime]

theorem monomial_localizationAt (q : Q) : monomial k Q (LocalizationAt z) q = algebraMap S (LocalizationAt z) (monomial k Q S q) := by
  unfold monomial; exact IsScalarTower.algebraMap_apply _ _ _ _

theorem const_localizationAt (a : k) : const k Q (LocalizationAt z) a = algebraMap S (LocalizationAt z) (const k Q S a) := by
  unfold const; exact IsScalarTower.algebraMap_apply _ _ _ _

theorem monomialIdeal_localizationAt_eq_map (E : Set (Fin r → ℤ)) :
    monomialIdeal k Q (LocalizationAt z) E = (monomialIdeal k Q S E).map (algebraMap S (LocalizationAt z)) := by
  rw [monomialIdeal_eq_map k Q (T := LocalizationAt z), monomialIdeal_eq_map k Q (T := S), Ideal.map_map, ← IsScalarTower.algebraMap_eq]

theorem unitFace_subset : unitFace k Q S z ⊆ (Q : Set (Fin r → ℤ)) := fun _ ⟨h, _⟩ => h

theorem mem_unitFace_iff (q : Q) : (q : Fin r → ℤ) ∈ unitFace k Q S z ↔ monomial k Q S q ∉ z :=
  ⟨fun ⟨_, h'⟩ => h', fun h => ⟨q.2, h⟩⟩

theorem add_mem_unitFace {a b : Fin r → ℤ} (ha : a ∈ unitFace k Q S z) (hb : b ∈ unitFace k Q S z) :
    a + b ∈ unitFace k Q S z := by
  obtain ⟨ha', hna⟩ := ha
  obtain ⟨hb', hnb⟩ := hb
  refine ⟨Q.add_mem ha' hb', ?_⟩
  have e : (⟨a + b, Q.add_mem ha' hb'⟩ : Q) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
  rw [e, ← monomial_mul]
  exact fun h => (hz.mem_or_mem h).elim hna hnb

theorem mem_unitFace_of_add_mem_left {a b : Fin r → ℤ} (ha : a ∈ Q) (hb : b ∈ Q) (h : a + b ∈ unitFace k Q S z) :
    a ∈ unitFace k Q S z := by
  obtain ⟨hab, hn⟩ := h
  refine ⟨ha, fun hza => hn ?_⟩
  have e : (⟨a + b, hab⟩ : Q) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [e, ← monomial_mul]
  exact Ideal.mul_mem_right _ _ hza

theorem zero_mem_unitFace : (0 : Fin r → ℤ) ∈ unitFace k Q S z := by
  refine ⟨Q.zero_mem, ?_⟩
  have e : (⟨0, Q.zero_mem⟩ : Q) = 0 := rfl
  rw [e, monomial_zero]
  exact (Ideal.ne_top_iff_one z).mp hz.ne_top

theorem isUnit_monomial_of_mem_unitFace (q : Q) (h : (q : Fin r → ℤ) ∈ unitFace k Q S z) : IsUnit (monomial k Q (LocalizationAt z) q) := by
  rw [monomial_localizationAt]
  exact IsLocalization.map_units (LocalizationAt z) (⟨monomial k Q S q, (mem_unitFace_iff q).mp h⟩ : z.primeCompl)

theorem monomial_mem_maximalIdeal_of_mem_nonUnitExponents (q : Q) (h : (q : Fin r → ℤ) ∈ nonUnitExponents k Q S z) :
    monomial k Q (LocalizationAt z) q ∈ IsLocalRing.maximalIdeal (LocalizationAt z) := by
  rw [monomial_localizationAt]
  have : monomial k Q S q ∈ z := by
    by_contra hc; exact h.2 ((mem_unitFace_iff q).mpr hc)
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalizationAt z) z _).mpr this

def saturationModUnitFace (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type u) [CommRing S]
    [Algebra (AddMonoidAlgebra k Q) S] (z : Ideal S) (E : Set (Fin r → ℤ)) : Set (Fin r → ℤ) :=
  {a | a ∈ Q ∧ ∃ f ∈ unitFace k Q S z, a + f ∈ E}

theorem subset_saturationModUnitFace {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) : E ⊆ saturationModUnitFace k Q S z E :=
  fun a ha => ⟨hE.1 ha, 0, zero_mem_unitFace, by simpa using ha⟩

theorem isMonoidIdeal_saturationModUnitFace {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) : IsMonoidIdeal Q (saturationModUnitFace k Q S z E) := by
  refine ⟨fun a ha => ha.1, fun a ha b hb => ⟨Q.add_mem ha.1 hb, ?_⟩⟩
  obtain ⟨-, f, hf, hE'⟩ := ha
  refine ⟨f, hf, ?_⟩
  have := hE.2 _ hE' b hb
  rwa [show a + b + f = a + f + b by abel]

theorem mem_saturationModUnitFace_of_add_mem {E : Set (Fin r → ℤ)} {a f : Fin r → ℤ} (ha : a ∈ Q) (hf : f ∈ unitFace k Q S z)
    (h : a + f ∈ saturationModUnitFace k Q S z E) : a ∈ saturationModUnitFace k Q S z E := by
  obtain ⟨-, f', hf', h'⟩ := h
  exact ⟨ha, f + f', add_mem_unitFace hf hf', by rwa [← add_assoc]⟩

theorem monomialIdeal_saturationModUnitFace {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) :
    monomialIdeal k Q (LocalizationAt z) (saturationModUnitFace k Q S z E) = monomialIdeal k Q (LocalizationAt z) E := by
  refine le_antisymm ?_ (monomialIdeal_mono k Q (subset_saturationModUnitFace hE))
  refine Ideal.span_le.mpr ?_
  rintro t ⟨q, ⟨-, f, hf, hqf⟩, rfl⟩
  have hfQ : f ∈ Q := unitFace_subset hf
  have h1 : monomial k Q (LocalizationAt z) q * monomial k Q (LocalizationAt z) ⟨f, hfQ⟩ ∈ monomialIdeal k Q (LocalizationAt z) E := by
    rw [monomial_mul]; exact monomial_mem_monomialIdeal k Q _ hqf
  exact (Ideal.mul_unit_mem_iff_mem _ (isUnit_monomial_of_mem_unitFace ⟨f, hfQ⟩ hf)).mp h1

theorem mul_mem_of_mem_span {T : Type*} [CommRing T] (I : Ideal T) (a : T) (s : Set T) (hs : ∀ g ∈ s, a * g ∈ I)
    (t : T) (ht : t ∈ Ideal.span s) : a * t ∈ I := by
  induction ht using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact I.add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left c hx

end

def DvdModUnitFace (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type u) [CommRing S]
    [Algebra (AddMonoidAlgebra k Q) S] (z : Ideal S) (y x : Fin r → ℤ) : Prop :=
  ∃ c ∈ Q, ∃ f1 ∈ unitFace k Q S z, ∃ f2 ∈ unitFace k Q S z, y + c + f1 = x + f2

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [hz : z.IsPrime] {FF : S}

theorem algebraMap_sub_const_mem_monomialIdeal_nonUnitExponents (H : FlatToricBoundaryHypotheses k Q p S z FF) :
    algebraMap S (LocalizationAt z) FF - const k Q (LocalizationAt z) p ∈ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) := by
  rw [monomialIdeal_localizationAt_eq_map, const_localizationAt, ← map_sub]
  exact Ideal.mem_map_of_mem _ H.sub_const_mem_monomialIdeal

theorem mem_of_algebraMap_mul_mem_monomialIdeal_nonUnitExponents (H : FlatToricBoundaryHypotheses k Q p S z FF) (t : LocalizationAt z)
    (h : algebraMap S (LocalizationAt z) FF * t ∈ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z)) : t ∈ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) := by
  refine H.pnzd t ?_
  have := sub_mem h (Ideal.mul_mem_right t _ (algebraMap_sub_const_mem_monomialIdeal_nonUnitExponents H))
  rwa [← sub_mul, sub_sub_cancel] at this

theorem mem_monomialIdeal_of_zero_mem {E : Set (Fin r → ℤ)} (h0 : (0 : Fin r → ℤ) ∈ E) (y : LocalizationAt z) : y ∈ monomialIdeal k Q (LocalizationAt z) E := by
  have : monomial k Q (LocalizationAt z) 0 ∈ monomialIdeal k Q (LocalizationAt z) E := monomial_mem_monomialIdeal k Q 0 h0
  rw [monomial_zero] at this
  rw [Ideal.eq_top_of_isUnit_mem _ this isUnit_one]
  exact Submodule.mem_top

theorem mem_monomialIdeal_of_mul_mem_of_finite_classes (H : FlatToricBoundaryHypotheses k Q p S z FF) (n : ℕ) : ∀ (X : Finset (Fin r → ℤ)), X.card = n →
    ∀ E, IsMonoidIdeal Q E →
    (∀ a ∈ Q, a ∉ E → ∃ x ∈ X, x ∈ Q ∧ ∃ f1 ∈ unitFace k Q S z, ∃ f2 ∈ unitFace k Q S z, a + f1 = x + f2) →
    ∀ y : LocalizationAt z, algebraMap S (LocalizationAt z) FF * y ∈ monomialIdeal k Q (LocalizationAt z) E → y ∈ monomialIdeal k Q (LocalizationAt z) E := by
  classical
  have := H.flat
  induction n with
  | zero =>
    intro X hX E hE hcov y _
    have h0 : (0 : Fin r → ℤ) ∈ E := by
      by_contra h
      obtain ⟨x, hx, -⟩ := hcov 0 Q.zero_mem h
      rw [Finset.card_eq_zero] at hX
      simp [hX] at hx
    exact mem_monomialIdeal_of_zero_mem h0 y
  | succ n ih =>
    intro X hX E hE hcov y hy
    set E1 := saturationModUnitFace k Q S z E with hE1def
    have hE1 : IsMonoidIdeal Q E1 := isMonoidIdeal_saturationModUnitFace hE
    rw [← monomialIdeal_saturationModUnitFace hE] at hy ⊢
    have hcov1 : ∀ a ∈ Q, a ∉ E1 → ∃ x ∈ X, x ∈ Q ∧ x ∉ E1 ∧
        ∃ f1 ∈ unitFace k Q S z, ∃ f2 ∈ unitFace k Q S z, a + f1 = x + f2 := by
      intro a ha haE
      obtain ⟨x, hxX, hxQ, f1, hf1, f2, hf2, he⟩ := hcov a ha (fun h => haE (subset_saturationModUnitFace hE h))
      refine ⟨x, hxX, hxQ, fun hx => haE ?_, f1, hf1, f2, hf2, he⟩
      exact mem_saturationModUnitFace_of_add_mem ha hf1 (he ▸ hE1.2 x hx f2 (unitFace_subset hf2))
    by_cases hall : ∀ a ∈ Q, a ∈ E1
    · exact mem_monomialIdeal_of_zero_mem (hall 0 Q.zero_mem) y
    push Not at hall
    obtain ⟨a0, ha0Q, ha0E⟩ := hall
    set X' := X.filter (fun x => x ∈ Q ∧ x ∉ E1) with hX'def
    set D : (Fin r → ℤ) → Finset (Fin r → ℤ) := fun x => X'.filter (fun w => DvdModUnitFace k Q S z w x) with hDdef
    have hX'ne : X'.Nonempty := by
      obtain ⟨x, hxX, hxQ, hxE, -⟩ := hcov1 a0 ha0Q ha0E
      exact ⟨x, Finset.mem_filter.mpr ⟨hxX, hxQ, hxE⟩⟩
    obtain ⟨x0, hx0X', hmax⟩ := Finset.exists_max_image X' (fun x => (D x).card) hX'ne
    obtain ⟨hx0X, hx0Q, hx0E⟩ := Finset.mem_filter.mp hx0X'
    have hup : ∀ b ∈ nonUnitExponents k Q S z, x0 + b ∈ E1 := by
      intro b hb
      by_contra hxb
      obtain ⟨x, hxX, hxQ, hxE, f1, hf1, f2, hf2, he⟩ := hcov1 (x0 + b) (Q.add_mem hx0Q hb.1) hxb
      have hxX' : x ∈ X' := Finset.mem_filter.mpr ⟨hxX, hxQ, hxE⟩
      have hsub : insert x (D x0) ⊆ D x := by
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact Finset.mem_filter.mpr ⟨hxX', 0, Q.zero_mem, 0, zero_mem_unitFace, 0, zero_mem_unitFace, by simp⟩
        · obtain ⟨hwX', c, hc, g1, hg1, g2, hg2, hw1⟩ := Finset.mem_filter.mp hw
          refine Finset.mem_filter.mpr ⟨hwX', c + b, Q.add_mem hc hb.1, g1 + f1, add_mem_unitFace hg1 hf1,
            f2 + g2, add_mem_unitFace hf2 hg2, ?_⟩
          linear_combination hw1 + he
      have hnot : x ∉ D x0 := by
        intro h
        obtain ⟨-, c, hc, g1, hg1, g2, hg2, hw1⟩ := Finset.mem_filter.mp h
        have hF : b + (f1 + c + g1) ∈ unitFace k Q S z := by
          have e : b + (f1 + c + g1) = g2 + f2 := by linear_combination he + hw1
          rw [e]; exact add_mem_unitFace hg2 hf2
        exact hb.2 (mem_unitFace_of_add_mem_left hb.1 (Q.add_mem (Q.add_mem (unitFace_subset hf1) hc) (unitFace_subset hg1)) hF)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at h1
      have h2 := hmax x hxX'
      omega
    set C : Set (Fin r → ℤ) := {a | a ∈ Q ∧ ∃ f1 ∈ unitFace k Q S z, ∃ f2 ∈ unitFace k Q S z, a + f1 = x0 + f2}
      with hCdef
    have hE2 : IsMonoidIdeal Q (E1 ∪ C) := by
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
    have hcov2 : ∀ a ∈ Q, a ∉ E1 ∪ C → ∃ x ∈ X.erase x0, x ∈ Q ∧
        ∃ f1 ∈ unitFace k Q S z, ∃ f2 ∈ unitFace k Q S z, a + f1 = x + f2 := by
      intro a ha haE2
      obtain ⟨x, hxX, hxQ, f1, hf1, f2, hf2, he⟩ := hcov a ha (fun h => haE2 (Or.inl (subset_saturationModUnitFace hE h)))
      refine ⟨x, Finset.mem_erase.mpr ⟨?_, hxX⟩, hxQ, f1, hf1, f2, hf2, he⟩
      rintro rfl
      exact haE2 (Or.inr ⟨ha, f1, hf1, f2, hf2, he⟩)
    have hy2 := ih (X.erase x0) (by rw [Finset.card_erase_of_mem hx0X, hX]; rfl) (E1 ∪ C) hE2 hcov2 y
      (monomialIdeal_mono k Q Set.subset_union_left hy)
    rw [monomialIdeal_union] at hy2
    have hcl : monomialIdeal k Q (LocalizationAt z) C ≤ Ideal.span {monomial k Q (LocalizationAt z) ⟨x0, hx0Q⟩} := by
      refine Ideal.span_le.mpr ?_
      rintro g ⟨q, ⟨hqQ, f1, hf1, f2, hf2, he⟩, rfl⟩
      have e : monomial k Q (LocalizationAt z) q * monomial k Q (LocalizationAt z) ⟨f1, unitFace_subset hf1⟩ =
          monomial k Q (LocalizationAt z) ⟨x0, hx0Q⟩ * monomial k Q (LocalizationAt z) ⟨f2, unitFace_subset hf2⟩ := by
        rw [monomial_mul, monomial_mul]; congr 1; exact Subtype.ext he
      refine (Ideal.mul_unit_mem_iff_mem _ (isUnit_monomial_of_mem_unitFace ⟨f1, unitFace_subset hf1⟩ hf1)).mp ?_
      rw [e]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    obtain ⟨e, he, w, hw, rfl⟩ := Submodule.mem_sup.mp hy2
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hcl hw)
    have h1 : monomial k Q (LocalizationAt z) ⟨x0, hx0Q⟩ * (algebraMap S (LocalizationAt z) FF * t) ∈ monomialIdeal k Q (LocalizationAt z) E1 := by
      have := sub_mem hy (Ideal.mul_mem_left _ (algebraMap S (LocalizationAt z) FF) he)
      convert this using 1; ring
    have h2 := mem_monomialIdeal_shift_of_monomial_mul_mem_of_flat k Q hE1 ⟨x0, hx0Q⟩ _ h1
    have h3 : algebraMap S (LocalizationAt z) FF * t ∈ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) := by
      refine monomialIdeal_mono k Q ?_ h2
      intro b hb
      exact ⟨hb.1, fun hbF => hx0E (mem_saturationModUnitFace_of_add_mem hx0Q hbF hb.2)⟩
    have h4 := mem_of_algebraMap_mul_mem_monomialIdeal_nonUnitExponents H t h3
    refine Ideal.add_mem _ he ?_
    rw [mul_comm]
    refine mul_mem_of_mem_span _ _ _ ?_ t h4
    rintro g ⟨q, hq, rfl⟩
    rw [monomial_mul]
    exact monomial_mem_monomialIdeal k Q _ (hup q hq)

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
