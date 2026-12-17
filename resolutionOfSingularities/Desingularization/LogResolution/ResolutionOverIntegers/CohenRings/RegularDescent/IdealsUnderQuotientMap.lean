import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.DefiningEquationQuotient
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient
open IsLocalRing

section
variable {p : ℕ} [hp : Fact p.Prime] {A S : Type u} [CommRing A] [CommRing S] {n : ℕ} {C : StrictLogChart p n S} {x : A}
  (fch : ChartOfAffine C A (Ideal.span {x})) (hxι : fch.ι x = Ideal.Quotient.mk _ C.monomial)
  (q : Ideal A) [q.IsPrime] (hxq : x ∈ q)
include hxι hxq

theorem surjective_mk_map_comp_toQuotient : Function.Surjective ((Ideal.Quotient.mk (q.map fch.ι)).comp fch.ι) := by
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, y, h⟩ := exists_sub_toQuotient_eq_pow_mul fch hxι 1 b
  refine ⟨r, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, ← neg_sub, h]
  exact neg_mem (Ideal.mul_mem_right _ _ (by rw [pow_one]; exact Ideal.mem_map_of_mem _ hxq))

theorem ker_mk_map_comp_toQuotient : RingHom.ker ((Ideal.Quotient.mk (q.map fch.ι)).comp fch.ι) = q := by
  ext r
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem _ h⟩
  have key : ∀ z ∈ q.map fch.ι, ∃ s ∈ q, ∃ y, z = fch.ι s + fch.ι x * y := by
    intro z hz
    change z ∈ Ideal.span (fch.ι '' q) at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, hs, rfl⟩ := hz
      exact ⟨s, hs, 0, by ring⟩
    | zero => exact ⟨0, q.zero_mem, 0, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨s, hs, y, rfl⟩ := hz
      obtain ⟨s', hs', y', rfl⟩ := hw
      exact ⟨s + s', q.add_mem hs hs', y + y', by rw [map_add]; ring⟩
    | smul c z _ hz =>
      obtain ⟨s, hs, y, rfl⟩ := hz
      obtain ⟨r', y', h'⟩ := exists_sub_toQuotient_eq_pow_mul fch hxι 1 c
      rw [pow_one] at h'
      refine ⟨r' * s, q.mul_mem_left _ hs, c * y + y' * fch.ι s, ?_⟩
      rw [smul_eq_mul, map_mul]
      linear_combination (fch.ι s) * h'
  obtain ⟨s, hs, y, hy⟩ := key _ h
  have h1 := mem_span_pow_of_toQuotient_eq_pow_mul fch hxι 1 (r - s) ⟨y, by rw [map_sub, hy, pow_one]; ring⟩
  rw [pow_one] at h1
  have h2 : r - s ∈ q := (Ideal.span_singleton_le_iff_mem _).2 hxq h1
  simpa using q.add_mem h2 hs

noncomputable def quotEquivQuotMap : A ⧸ q ≃+* (S ⧸ Ideal.span {StrictLogChart.definingEquation p C}) ⧸ q.map fch.ι :=
  (Ideal.quotEquivOfEq (ker_mk_map_comp_toQuotient fch hxι q hxq).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_mk_map_comp_toQuotient fch hxι q hxq))

theorem isPrime_map_toQuotient : (q.map fch.ι).IsPrime := by
  have : IsDomain ((S ⧸ Ideal.span {StrictLogChart.definingEquation p C}) ⧸ q.map fch.ι) :=
    Function.Injective.isDomain (quotEquivQuotMap fch hxι q hxq).symm.toRingHom (quotEquivQuotMap fch hxι q hxq).symm.injective
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem comap_map_toQuotient : (q.map fch.ι).comap fch.ι = q := by
  have h := ker_mk_map_comp_toQuotient fch hxι q hxq
  rw [← RingHom.comap_ker, Ideal.mk_ker] at h
  exact h

theorem height_map_toQuotient [IsNoetherianRing A] : (q.map fch.ι).height = q.height := by
  letI := fch.ι.toAlgebra
  haveI := flat_quotient_definingEquation fch hxι
  haveI := C.noeth
  haveI := isPrime_map_toQuotient fch hxι q hxq
  haveI : (q.map (algebraMap A (S ⧸ Ideal.span {StrictLogChart.definingEquation p C}))).LiesOver q :=
    ⟨(comap_map_toQuotient fch hxι q hxq).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q
    (q.map (algebraMap A (S ⧸ Ideal.span {StrictLogChart.definingEquation p C})))
  rw [Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  exact h

end

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
