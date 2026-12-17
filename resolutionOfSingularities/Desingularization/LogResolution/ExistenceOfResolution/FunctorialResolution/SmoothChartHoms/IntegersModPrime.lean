import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.DualNumbers
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntegersModPrime
universe u

section

variable (p : ℕ)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime : Type := ℤ ⧸ Ideal.span {((p : ℕ) : ℤ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.ringHom_intModPrime_ext {X : Type*} [Ring X] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p →+* X) : f = g :=
  Ideal.Quotient.ringHom_ext (RingHom.ext_int _ _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.algebraIntModPrime (X : Type*) [CommRing X] (h : ((p : ℕ) : X) = 0) : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) X :=
  (Ideal.Quotient.lift _ (Int.castRingHom X) (fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    simp [h])).toAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.natCast_eq_zero_quotient (S : Type*) [CommRing S] : ((p : ℕ) : S ⧸ Ideal.span {((p : ℕ) : S)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)})), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_quotient_prime (S : Type u) [CommRing S] [Algebra.FormallySmooth ℤ S] :
    letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.algebraIntModPrime p (S ⧸ Ideal.span {((p : ℕ) : S)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.natCast_eq_zero_quotient p S)
    Algebra.FormallySmooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) (S ⧸ Ideal.span {((p : ℕ) : S)}) := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.algebraIntModPrime p (S ⧸ Ideal.span {((p : ℕ) : S)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.natCast_eq_zero_quotient p S)
  refine Algebra.FormallySmooth.of_comp_surjective (fun C _ _ I hI ψ => ?_)
  have hpC : ((p : ℕ) : C) = 0 := by
    rw [← map_natCast (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) C), ← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : ℤ)})),
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  let ψ' : S →ₐ[ℤ] C ⧸ I :=
    { (ψ.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}))) with
      commutes' := fun n => by simp }
  let ℓ := Algebra.FormallySmooth.lift I ⟨2, hI⟩ ψ'
  let ℓb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* C :=
    Ideal.Quotient.lift _ ℓ.toRingHom (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      simp [hpC])
  refine ⟨{ ℓb with commutes' := fun c => ?_ }, ?_⟩
  · exact RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.ringHom_intModPrime_ext p (ℓb.comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) _)) (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) C)) c
  · ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Algebra.FormallySmooth.mk_lift I ⟨2, hI⟩ ψ' s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_int {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Algebra.FormallySmooth ℤ S := by
  have he := C.etale
  algebraize [C.τ]
  exact Algebra.FormallySmooth.comp ℤ (MvPolynomial (Fin n) ℤ) S

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.essFiniteType_int {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Algebra.EssFiniteType ℤ S := by
  have he := C.eft
  algebraize [C.τ]
  exact Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n) ℤ) S

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntegersModPrime
