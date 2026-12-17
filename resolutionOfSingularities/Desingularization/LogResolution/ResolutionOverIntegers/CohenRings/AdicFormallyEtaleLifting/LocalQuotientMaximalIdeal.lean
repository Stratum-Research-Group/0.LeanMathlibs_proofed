import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystems

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

universe u

section

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem ne_top_of_isLocalRing_quotient {I : Ideal R} [IsLocalRing (R ⧸ I)] : I ≠ ⊤ :=
  Ideal.Quotient.nontrivial_iff.mp inferInstance

theorem le_maximalIdeal_of_isLocalRing_quotient {I : Ideal R} [IsLocalRing (R ⧸ I)] : I ≤ maximalIdeal R :=
  le_maximalIdeal ne_top_of_isLocalRing_quotient

theorem mk_mem_maximalIdeal_iff {I : Ideal R} [IsLocalRing (R ⧸ I)] (y : R) :
    Ideal.Quotient.mk I y ∈ maximalIdeal (R ⧸ I) ↔ y ∈ maximalIdeal R := by
  simp only [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hy
    exact h (hy.map _)
  · intro h hu
    obtain ⟨z, hz⟩ := hu.exists_right_inv
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hz
    apply h
    by_contra hy
    have h1 : y * w ∈ maximalIdeal R :=
      Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).mpr hy)
    have h2 : y * w - (y * w - 1) ∈ maximalIdeal R := Ideal.sub_mem _ h1 (le_maximalIdeal_of_isLocalRing_quotient hz)
    rw [sub_sub_cancel] at h2
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h2)

theorem map_maximalIdeal_of_isLocalRing_quotient {I : Ideal R} [IsLocalRing (R ⧸ I)] :
    (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
  ext q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.mem_quotient_iff_mem_sup, mk_mem_maximalIdeal_iff, sup_eq_left.mpr le_maximalIdeal_of_isLocalRing_quotient]

theorem mk_mem_maximalIdeal_sq_iff {I : Ideal R} [IsLocalRing (R ⧸ I)] (y : R) :
    Ideal.Quotient.mk I y ∈ maximalIdeal (R ⧸ I) ^ 2 ↔ y ∈ maximalIdeal R ^ 2 ⊔ I := by
  rw [← map_maximalIdeal_of_isLocalRing_quotient, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup]

theorem mul_mem_maximalIdeal_sq {y z : R} (hy : y ∈ maximalIdeal R) (hz : z ∈ maximalIdeal R) :
    y * z ∈ maximalIdeal R ^ 2 := by
  rw [pow_two]
  exact Ideal.mul_mem_mul hy hz

end

theorem partRegularSystemQuotientOfAppend : PartRegularSystemQuotientOfAppend.{u} := by
  intro R _ _ n k a b _ hab
  refine ⟨fun j => (mk_mem_maximalIdeal_iff _).mpr (by simpa using hab.1 (Fin.natAdd n j)),
    fun d hd j => ?_⟩
  choose d' hd' using fun j => Ideal.Quotient.mk_surjective (d j)
  have hsum : (∑ j, d' j * b j) ∈ maximalIdeal R ^ 2 ⊔ spanRange a := by
    rw [← mk_mem_maximalIdeal_sq_iff]
    have e : Ideal.Quotient.mk (spanRange a) (∑ j, d' j * b j) =
        ∑ j, d j * Ideal.Quotient.mk (spanRange a) (b j) := by
      simp only [map_sum, map_mul, hd']
    rw [e]
    exact hd
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsum
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hv
  have key := hab.2 (Fin.append (fun i => -c i) d')
  rw [Fin.sum_univ_add] at key
  simp only [Fin.append_left, Fin.append_right] at key
  have hmem : (∑ i, -c i * a i + ∑ j, d' j * b j) ∈ maximalIdeal R ^ 2 := by
    have e : (∑ i, -c i * a i + ∑ j, d' j * b j) = u := by
      have hc' : (∑ i, c i * a i) = v := by simpa [smul_eq_mul] using hc
      rw [eq_sub_of_add_eq huv, ← hc']
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    rw [e]
    exact hu
  have := key hmem (Fin.natAdd n j)
  simp only [Fin.append_right] at this
  rw [← hd' j]
  exact (mk_mem_maximalIdeal_iff _).mpr this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
