import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SeparatingCone
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

theorem monomial_add (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (q q' : Q) :
    monomial k Q T (q + q') = monomial k Q T q * monomial k Q T q' := by
  unfold monomial; rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

theorem monomial_zero (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] : monomial k Q T 0 = 1 := by
  unfold monomial; rw [← AddMonoidAlgebra.one_def, map_one]

theorem monomialOrZero_eq_monomial_of_mem (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] {a : Fin r → ℤ}
    (h : a ∈ Q) : monomialOrZero k Q T a = monomial k Q T ⟨a, h⟩ := by
  unfold monomialOrZero; rw [dif_pos h]

theorem monomial_mem_monomialIdeal (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] {E : Set (Fin r → ℤ)}
    (q : Q) (hq : (q : Fin r → ℤ) ∈ E) : monomial k Q T q ∈ monomialIdeal k Q T E :=
  Ideal.subset_span ⟨q, hq, rfl⟩

theorem monomialIdeal_mono (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] {E E' : Set (Fin r → ℤ)}
    (h : E ⊆ E') : monomialIdeal k Q T E ≤ monomialIdeal k Q T E' :=
  Ideal.span_mono (fun _ ⟨q, hq, ht⟩ => ⟨q, h hq, ht⟩)

theorem isMonoidIdeal_empty : IsMonoidIdeal Q ∅ := ⟨Set.empty_subset _, fun _ ha => ha.elim⟩

theorem map_monomialIdeal {T1 T2 : Type u} [CommRing T1] [CommRing T2] [Algebra (AddMonoidAlgebra k Q) T1]
    [Algebra (AddMonoidAlgebra k Q) T2] (g : T1 →+* T2)
    (hg : ∀ x, g (algebraMap (AddMonoidAlgebra k Q) T1 x) = algebraMap (AddMonoidAlgebra k Q) T2 x)
    (E : Set (Fin r → ℤ)) : (monomialIdeal k Q T1 E).map g = monomialIdeal k Q T2 E := by
  unfold monomialIdeal; rw [Ideal.map_span]; congr 1; ext t
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, hg _⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨monomial k Q T1 q, ⟨q, hq, rfl⟩, hg _⟩
end

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem algebraMap_localizationAt_eq (x : AddMonoidAlgebra k Q) :
    algebraMap (AddMonoidAlgebra k Q) (LocalizationAt z) x = algebraMap S (LocalizationAt z) (algebraMap _ S x) :=
  IsScalarTower.algebraMap_apply _ _ _ _

theorem monomial_localizationQuotient_eq_mk (q : Q) : monomial k Q (LocalizationQuotient z FF) q =
    Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF}) (algebraMap S (LocalizationAt z) (monomial k Q S q)) := by
  unfold monomial
  show (Ideal.Quotient.mk _) (algebraMap (AddMonoidAlgebra k Q) (LocalizationAt z) _) = _
  rw [algebraMap_localizationAt_eq]

theorem isFaceOfSaturated_unitFace (hyp : FlatToricBoundaryHypotheses k Q p S z FF) : IsFaceOfSaturated Q (unitFace k Q S z) where
  zero := ⟨Q.zero_mem, by
    have : monomial k Q S ⟨0, Q.zero_mem⟩ = 1 := monomial_zero (k := k) S
    rw [this]; exact fun h => (‹z.IsPrime›).ne_top ((Ideal.eq_top_iff_one z).mpr h)⟩
  sub := fun a ⟨h, _⟩ => h
  add := by
    rintro a ⟨ha, hna⟩ b ⟨hb, hnb⟩
    refine ⟨Q.add_mem ha hb, ?_⟩
    have : monomial k Q S ⟨a + b, Q.add_mem ha hb⟩ = monomial k Q S ⟨a, ha⟩ * monomial k Q S ⟨b, hb⟩ :=
      monomial_add (k := k) S ⟨a, ha⟩ ⟨b, hb⟩
    rw [this]; intro h
    rcases (‹z.IsPrime›).mem_or_mem h with h | h
    · exact hna h
    · exact hnb h
  face := by
    rintro a ha b hb ⟨hab, hn⟩
    refine ⟨ha, fun h => hn ?_⟩
    have : monomial k Q S ⟨a + b, hab⟩ = monomial k Q S ⟨a, ha⟩ * monomial k Q S ⟨b, hb⟩ :=
      monomial_add (k := k) S ⟨a, ha⟩ ⟨b, hb⟩
    rw [this]; exact z.mul_mem_right _ h
  sat := hyp.toric.2.1

theorem isUnit_monomial_of_mem_unitFace (q : Q) (hq : (q : Fin r → ℤ) ∈ unitFace k Q S z) :
    IsUnit (monomial k Q (LocalizationQuotient z FF) q) := by
  obtain ⟨h, hnz⟩ := hq
  have hu : IsUnit (algebraMap S (LocalizationAt z) (monomial k Q S q)) :=
    IsLocalization.map_units (LocalizationAt z) (⟨monomial k Q S q, hnz⟩ : z.primeCompl)
  rw [monomial_localizationQuotient_eq_mk]; exact hu.map _

theorem span_algebraMap_ne_top (hyp : FlatToricBoundaryHypotheses k Q p S z FF) :
    Ideal.span {algebraMap S (LocalizationAt z) FF} ≠ ⊤ := by
  intro h
  have hm : algebraMap S (LocalizationAt z) FF ∈ IsLocalRing.maximalIdeal (LocalizationAt z) := by
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalizationAt z) z FF).mpr hyp.FFz
  have : Ideal.span {algebraMap S (LocalizationAt z) FF} ≤ IsLocalRing.maximalIdeal (LocalizationAt z) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  rw [h] at this
  exact (IsLocalRing.maximalIdeal.isMaximal (LocalizationAt z)).ne_top (top_le_iff.mp this)

theorem isLocalRing_localizationQuotient (hyp : FlatToricBoundaryHypotheses k Q p S z FF) : IsLocalRing (LocalizationQuotient z FF) := by
  have := Ideal.Quotient.nontrivial_iff.mpr (span_algebraMap_ne_top hyp)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem isNoetherianRing_localizationQuotient (hyp : FlatToricBoundaryHypotheses k Q p S z FF) : IsNoetherianRing (LocalizationQuotient z FF) := by
  have : IsNoetherianRing (LocalizationAt z) := IsLocalization.isNoetherianRing z.primeCompl _ hyp.noeth
  infer_instance

theorem monomialIdeal_nonUnitExponents_isPrime (hyp : FlatToricBoundaryHypotheses k Q p S z FF) : (monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z)).IsPrime := by
  set I : Ideal (LocalizationAt z) := Ideal.span {const k Q (LocalizationAt z) p} ⊔ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) with hIdef
  have hI : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hyp.dom0
  have hMIsz : (monomialIdeal k Q S (nonUnitExponents k Q S z)).map (algebraMap S (LocalizationAt z)) = monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) :=
    map_monomialIdeal (algebraMap S (LocalizationAt z)) (fun x => (algebraMap_localizationAt_eq x).symm) _
  have hd : algebraMap S (LocalizationAt z) FF - const k Q (LocalizationAt z) p ∈ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) := by
    rw [← hMIsz]
    have := Ideal.mem_map_of_mem (algebraMap S (LocalizationAt z)) hyp.sub_const_mem_monomialIdeal
    rwa [map_sub, const, ← algebraMap_localizationAt_eq] at this
  have hFFI : algebraMap S (LocalizationAt z) FF ∈ I := by
    have := I.add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left (Ideal.subset_span rfl))
    simpa using this
  have hmap : I.map (Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF})) =
      monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z) := by
    rw [hIdef, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      map_monomialIdeal (Ideal.Quotient.mk _) (fun x => rfl)]
    apply sup_eq_right.mpr
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF}) (algebraMap S (LocalizationAt z) FF) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF})) hd
    rw [map_monomialIdeal (Ideal.Quotient.mk _) (fun x => rfl), map_sub, h1, zero_sub, neg_mem_iff] at h2
    exact h2
  rw [← hmap]
  refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hFFI)

theorem monomial_ne_zero (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (q : Q) :
    monomial k Q (LocalizationQuotient z FF) q ≠ 0 := by
  intro h
  have := ((hA Q p S z FF hyp).2.1 ∅ isMonoidIdeal_empty q).mp (by rw [h]; exact zero_mem _)
  obtain ⟨f, -, hf⟩ := this
  exact hf

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
