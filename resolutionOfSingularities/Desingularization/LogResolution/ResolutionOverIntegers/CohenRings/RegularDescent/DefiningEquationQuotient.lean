import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.SMulRegularSubMul
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient
open IsLocalRing

theorem eq_of_add_one_eq_add_one {a b : WithBot ℕ∞} (h : a + 1 = b + 1) : a = b := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe
  · rfl
  · rename_i b
    rw [WithBot.bot_add] at h
    exact absurd h (fun h' => WithBot.bot_ne_coe (a := b + 1) (h'.trans (by norm_cast)))
  · rename_i a
    rw [WithBot.bot_add] at h
    exact absurd h.symm (fun h' => WithBot.bot_ne_coe (a := a + 1) (h'.trans (by norm_cast)))
  · rename_i a b
    have h' : a + 1 = b + 1 := by exact_mod_cast h
    exact congrArg _ (ENat.add_left_injective_of_ne_top (by simp) h')

theorem isLocalization_atPrime_quotient {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] (Q' : Ideal S) [Q'.IsPrime]
    [IsLocalization.AtPrime T Q'] (f : S) (hf : f ∈ Q') [(Q'.map (Ideal.Quotient.mk (Ideal.span {f}))).IsPrime] :
    IsLocalization.AtPrime (T ⧸ (Ideal.span {f}).map (algebraMap S T))
      (Q'.map (Ideal.Quotient.mk (Ideal.span {f}))) := by
  have hle : Ideal.span {f} ≤ Q' := (Ideal.span_singleton_le_iff_mem _).2 hf
  have e : Algebra.algebraMapSubmonoid (S ⧸ Ideal.span {f}) Q'.primeCompl =
      (Q'.map (Ideal.Quotient.mk (Ideal.span {f}))).primeCompl := by
    ext y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    show (_ ∈ Submonoid.map _ _) ↔ _
    rw [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨s', hs', he⟩ h
      have he' : Ideal.Quotient.mk (Ideal.span {f}) s' = Ideal.Quotient.mk (Ideal.span {f}) s := he
      rw [← he'] at h
      exact hs' ((Ideal.mem_quotient_iff_mem hle).1 h)
    · intro hs
      exact ⟨s, fun h => hs (Ideal.mem_map_of_mem _ h), rfl⟩
  have inst : IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ Ideal.span {f}) Q'.primeCompl)
      (T ⧸ (Ideal.span {f}).map (algebraMap S T)) := inferInstance
  rw [e] at inst
  exact inst

section
variable {p : ℕ} [hp : Fact p.Prime] {A S : Type u} [CommRing A] [CommRing S] {n : ℕ} {C : StrictLogChart p n S} {x : A}
  (fch : ChartOfAffine C A (Ideal.span {x})) (hxι : fch.ι x = Ideal.Quotient.mk _ C.monomial)
include hxι

theorem exists_sub_toQuotient_eq_pow_mul (m : ℕ) (b : S ⧸ Ideal.span {StrictLogChart.definingEquation p C}) :
    ∃ (r : A) (y : S ⧸ Ideal.span {StrictLogChart.definingEquation p C}), b - fch.ι r = fch.ι x ^ m * y := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨r, y, h⟩ := (fch.modπ m).1 s
  exact ⟨r, Ideal.Quotient.mk _ y, by rw [h, hxι, map_mul, map_pow]⟩

theorem mem_span_pow_of_toQuotient_eq_pow_mul (m : ℕ) (r : A) (h : ∃ y : S ⧸ Ideal.span {StrictLogChart.definingEquation p C}, fch.ι r = fch.ι x ^ m * y) :
    r ∈ Ideal.span {x} ^ m := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (fch.modπ m).2 r ⟨y', by rw [hy, hxι, map_mul, map_pow]⟩

theorem quotientMk_natCast_eq_toQuotient_mul_cofactor : (Ideal.Quotient.mk (Ideal.span {StrictLogChart.definingEquation p C}) (p : S)) =
    fch.ι x * Ideal.Quotient.mk _ C.g := by
  rw [hxι, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Ideal.mem_span_singleton_self _

theorem isAdicComplete_quotient_definingEquation : IsAdicComplete (Ideal.span {fch.ι x}) (S ⧸ Ideal.span {StrictLogChart.definingEquation p C}) := by
  haveI := C.noeth
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.isAdicComplete_map_quotient _ C.complete (Ideal.span {StrictLogChart.definingEquation p C})
  have e : (Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i}).map
      (Ideal.Quotient.mk (Ideal.span {StrictLogChart.definingEquation p C})) = Ideal.span {fch.ι x} := by
    rw [Ideal.map_span, Set.image_pair]
    have hx' : Ideal.Quotient.mk (Ideal.span {StrictLogChart.definingEquation p C}) (∏ i, C.τ (MvPolynomial.X i) ^ C.α i) = fch.ι x := by
      rw [hxι]; rfl
    rw [hx', quotientMk_natCast_eq_toQuotient_mul_cofactor fch hxι]
    apply le_antisymm
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩, Ideal.mem_span_singleton_self _⟩
    · exact Ideal.span_mono (Set.subset_insert _ _)
  rw [e] at h
  exact h

theorem natCast_mem_span_singleton : (p : A) ∈ Ideal.span {x} := by
  have := mem_span_pow_of_toQuotient_eq_pow_mul fch hxι 1 (p : A) ⟨Ideal.Quotient.mk _ C.g, by rw [map_natCast, pow_one, ← quotientMk_natCast_eq_toQuotient_mul_cofactor fch hxι]; rfl⟩
  rwa [pow_one] at this

theorem flat_quotient_definingEquation [IsNoetherianRing A] :
    letI := fch.ι.toAlgebra; Module.Flat A (S ⧸ Ideal.span {StrictLogChart.definingEquation p C}) := by
  letI := fch.ι.toAlgebra
  exact flat_of_isAdicComplete (x := x) (fun m b => exists_sub_toQuotient_eq_pow_mul fch hxι m b) (fun m r h => mem_span_pow_of_toQuotient_eq_pow_mul fch hxι m r h)
    (isAdicComplete_quotient_definingEquation fch hxι)

end

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
