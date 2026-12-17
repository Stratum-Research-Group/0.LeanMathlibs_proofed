import Foliation.Curves.GlobalStep.InvariantIdealsSumProduct
import Foliation.Curves.GlobalStep.DerivPowerChartIndependence
import Foliation.Curves.GlobalStep.DescentIdealChain
import Foliation.Curves.GlobalStep.CompositumTraceDescent

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_isUnitIn_mul_isIntegral_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ spec A) {L : Type u} [Field L] [Algebra K L] (z : L)
    (hz : IsIntegral R z) : ∃ b ∈ A, IsUnitIn R b ∧ IsIntegral A (algebraMap K L b * z) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  obtain ⟨p, hp, hpU, -, hloc⟩ := hB.atPrime hAR hR
  let _ : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have := hloc
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl z hz
  refine ⟨((m : A) : K), (m : A).2, ?_, ?_⟩
  · by_contra h; exact m.2 ((hpU m).2 h)
  · have e : m • z = algebraMap K L ((m : A) : K) * z := by
      rw [Submonoid.smul_def, Algebra.smul_def]; rfl
    rw [← e]; exact hm

theorem exists_isUnitIn_mul_mem_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ spec A) {r : K} (hr : r ∈ R) :
    ∃ b ∈ A, IsUnitIn R b ∧ b * r ∈ A := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have h1 : r ∈ spanIn R {1} := by rw [spanIn_one]; exact hr
  obtain ⟨b, hb, hbU, hbr⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).1 h1
  rw [spanIn_one] at hbr
  exact ⟨b, hb, hbU, hbr⟩

theorem mem_of_forall_mem_spec_exists_isUnitIn_mul_mem {A : Subalgebra k K} {L : Type u} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {A' : Subalgebra k L} (hAA' : ∀ a ∈ A, algebraMap K L a ∈ A') (J : Ideal A') (x : A')
    (h : ∀ R ∈ spec A, ∃ b ∈ A, IsUnitIn R b ∧ ∀ y : A', (y : L) = algebraMap K L b * x → y ∈ J) : x ∈ J := by
  let ψ : A →+* A' := (algebraMap K L).restrict A A' hAA'
  let I : Ideal A := Ideal.comap ψ (Submodule.comap (LinearMap.mulRight A' x) J)
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
    have hRs : localizationAt A M ∈ spec A := ⟨M, hM.isPrime, rfl⟩
    obtain ⟨b, hb, hbU, hbJ⟩ := h _ hRs
    have hbI : (⟨b, hb⟩ : A) ∈ I := by
      show ψ ⟨b, hb⟩ * x ∈ J
      exact hbJ _ rfl
    have hbM := hIM hbI
    have hN : (b : K) ∈ nonUnits (localizationAt A M) := (mem_nonUnits_localizationAt_iff hM.isPrime ⟨b, hb⟩).2 hbM
    exact hN.2 hbU
  have h1 : (1 : A) ∈ I := by rw [hI]; trivial
  have h2 : ψ 1 * x ∈ J := h1
  rwa [map_one, one_mul] at h2

end

end Foliation.Curves.GlobalStep
