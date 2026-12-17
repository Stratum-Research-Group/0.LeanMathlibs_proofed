import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.SpanCardinalityBounds
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open IsLocalRing
universe u

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {z : Fin n → R}

theorem span_image_le_maximalIdeal (hspan : Ideal.span (Set.range z) = maximalIdeal R) (S : Finset (Fin n)) :
    Ideal.span (z '' (S : Set (Fin n))) ≤ maximalIdeal R := by
  rw [Ideal.span_le]
  rintro _ ⟨l, -, rfl⟩
  exact mem_maximalIdeal_of_span_range_eq hspan l

theorem span_image_ne_top (hspan : Ideal.span (Set.range z) = maximalIdeal R) (S : Finset (Fin n)) :
    Ideal.span (z '' (S : Set (Fin n))) ≠ ⊤ := fun h =>
  (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ span_image_le_maximalIdeal hspan S))

theorem isPrime_span_image (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (S : Finset (Fin n)) : (Ideal.span (z '' (S : Set (Fin n)))).IsPrime := by
  classical
  set I := Ideal.span (z '' (S : Set (Fin n))) with hI
  have hIm : I ≤ maximalIdeal R := span_image_le_maximalIdeal hspan S
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (span_image_ne_top hspan S)
  haveI : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hd1 := ringKrullDim_le_ringKrullDim_quotient_add_card (S.image z) (by
    rw [ringJacobson_eq_maximalIdeal]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨l, -, rfl⟩ := hx
    exact mem_maximalIdeal_of_span_range_eq hspan l)
  rw [Finset.coe_image, ← hI, hdim] at hd1
  let T : Finset (Fin n) := Finset.univ \ S
  let g := Ideal.Quotient.mk I
  have hmax : maximalIdeal (R ⧸ I) = Ideal.span (g '' (z '' (T : Set (Fin n)))) := by
    apply le_antisymm
    · intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hx : x ∈ maximalIdeal R := by
        by_contra hx
        rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
        exact hq (hx.map g)
      rw [← hspan] at hx
      have hsplit : Set.range z = z '' (S : Set (Fin n)) ∪ z '' (T : Set (Fin n)) := by
        rw [← Set.image_union, ← Set.image_univ]
        congr 1
        ext i
        by_cases hi : i ∈ S <;> simp [T, hi]
      rw [hsplit, Ideal.span_union] at hx
      have := Ideal.mem_map_of_mem g hx
      rw [Ideal.map_sup, ← hI, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span] at this
      exact this
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨l, -, rfl⟩, rfl⟩
      show g (z l) ∈ maximalIdeal (R ⧸ I)
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
      have hm : z l * y' - 1 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
        exact sub_eq_zero.2 hy
      have h1 : (1 : R) ∈ maximalIdeal R := by
        have := Ideal.sub_mem _ (Ideal.mul_mem_right y' _ (mem_maximalIdeal_of_span_range_eq hspan l)) (hIm hm)
        simpa using this
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hsf : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n - S.card := by
    rw [hmax]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    calc (g '' (z '' (T : Set (Fin n)))).ncard ≤ (z '' (T : Set (Fin n))).ncard :=
          Set.ncard_image_le (Set.toFinite _)
      _ ≤ T.card := ncard_image_finset_le z T
      _ = n - S.card := by simp [T, Finset.card_sdiff]
  have hcard : (S.image z).card ≤ S.card := Finset.card_image_le
  obtain ⟨m, hm⟩ := exists_natCast_eq_of_nonneg_of_le (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ I))
    (ringKrullDim_le_spanFinrank_maximalIdeal (R := R ⧸ I))
  rw [hm] at hd1
  have hnm : n ≤ m + (S.image z).card := by exact_mod_cast hd1
  haveI : IsRegularLocalRing (R ⧸ I) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R ⧸ I) (by
      rw [hm]
      exact_mod_cast (show (maximalIdeal (R ⧸ I)).spanFinrank ≤ m by omega))
  haveI := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.IntegrallyClosedOfRegularModelPoint.IsRegularLocalRing.isDomain (R ⧸ I)
  exact (Ideal.Quotient.isDomain_iff_prime I).1 this

theorem height_span_image_eq_card (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (S : Finset (Fin n)) : (Ideal.span (z '' (S : Set (Fin n)))).height = S.card := by
  classical
  apply le_antisymm
  · refine (Ideal.height_le_spanFinrank _ (span_image_ne_top hspan S)).trans ?_
    have h1 : (Ideal.span (z '' (S : Set (Fin n)))).spanFinrank ≤ (z '' (S : Set (Fin n))).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
    exact_mod_cast h1.trans (ncard_image_finset_le z S)
  · induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      haveI := isPrime_span_image hspan hdim S
      haveI := isPrime_span_image hspan hdim (insert a S)
      have hlt : Ideal.span (z '' (S : Set (Fin n))) <
          Ideal.span (z '' ((insert a S : Finset (Fin n)) : Set (Fin n))) := by
        refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) ?_
        intro h
        apply notMem_span_image_of_notMem hspan hdim S a ha
        rw [h]
        exact Ideal.subset_span ⟨a, by simp, rfl⟩
      have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      calc (S.card : ℕ∞) + 1 ≤ (Ideal.span (z '' (S : Set (Fin n)))).height + 1 := by gcongr
        _ ≤ _ := this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
