import Mathlib
open Polynomial
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

theorem sq_le_of_le {P : Type*} [CommRing P] (I : Ideal P) (G : P[X]) (J : Ideal P[X])
    (hJ : J ≤ I.map C ⊔ Ideal.span {G}) : J ^ 2 ≤ (I ^ 2).map C ⊔ Ideal.span {G} := by
  refine (Ideal.pow_right_mono hJ 2).trans ?_
  rw [sq, Ideal.mul_le]
  intro r hr s hs
  obtain ⟨r1, hr1, r2, hr2, rfl⟩ := Submodule.mem_sup.1 hr
  obtain ⟨s1, hs1, s2, hs2, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr2
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hs2
  refine Submodule.mem_sup.2 ⟨r1 * s1, ?_, (r1 * d + c * s1 + c * d * G) * G,
    Ideal.mem_span_singleton'.2 ⟨_, rfl⟩, by ring⟩
  rw [Ideal.map_pow, sq]
  exact Ideal.mul_mem_mul hr1 hs1

theorem good_of_firstHomologyCotangent {P : Type*} [CommRing P] (I : Ideal P) (G : P[X]) (hG : G.Monic) (J : Ideal P[X])
    (hJ : J ≤ I.map C ⊔ Ideal.span {G}) (F : P[X]) (hd : F.degree < G.degree) (hF : F ∈ J ^ 2) (k : ℕ) :
    F.coeff k ∈ I ^ 2 := by
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (sq_le_of_le I G J hJ hF)
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  rcases subsingleton_or_nontrivial (P ⧸ I ^ 2) with hs | hn
  · rw [← Ideal.Quotient.eq_zero_iff_mem]; exact Subsingleton.elim _ _
  set q := Ideal.Quotient.mk (I ^ 2)
  have hu0 : u.map q = 0 := by
    ext n
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_C_iff.1 hu n
  have h1 : (u + w * G).map q = w.map q * G.map q := by
    rw [Polynomial.map_add, hu0, zero_add, Polynomial.map_mul]
  have h0 : (u + w * G).map q = 0 := by
    by_contra hne
    refine (hG.map q).not_dvd_of_degree_lt hne ?_ ⟨w.map q, by rw [h1, mul_comm]⟩
    rw [hG.degree_map]
    exact lt_of_le_of_lt degree_map_le hd
  have := congrArg (fun f => f.coeff k) h0
  simp only [coeff_map, coeff_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
