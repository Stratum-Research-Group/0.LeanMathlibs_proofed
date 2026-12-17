import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH]

theorem coe_prod_pow_eq_prod_chartUnits_zpow {T : Subalgebra k KH} {πR : Set KH} (C : LogCoordinates T πR) (e : Fin C.r → T)
    (he : ∀ l, (e l : KH) = C.boundaryEquation l) (a : Fin C.r → ℕ) :
    ((∏ l, e l ^ a l : T) : KH) = ((∏ i, C.e i ^ ((a i : ℕ) : ℤ) : KHˣ) : KH) := by
  rw [MonomialDegreeIdeal.coe_prod_chartUnits_zpow]
  simp [monomial, he]

theorem exists_unit_mul_prod_pow_eq_of_subset_radicalIn {T : Subalgebra k KH} {πR : Set KH} (C : LogCoordinates T πR) (hC : IsPositiveOrthant C) (e : Fin C.r → T)
    (he : ∀ l, (e l : KH) = C.boundaryEquation l) (mm : T) (hmm : mm ≠ 0) (hB : πR ⊆ radicalIn T {(mm : KH)}) :
    ∃ (c : Tˣ) (na : Fin C.r → ℕ), mm = c * ∏ l, e l ^ na l := by
  obtain ⟨a, ha, u, hu, hm⟩ := C.mono mm mm.2 (fun h => hmm (Subtype.ext h)) hB
  have hnn := (hC a).1 ha
  set na : Fin C.r → ℕ := fun j => (a j).toNat with hna
  have hab : a = fun j => ((na j : ℕ) : ℤ) := funext fun j => (Int.toNat_of_nonneg (hnn j)).symm
  rw [hab, ← coe_prod_pow_eq_prod_chartUnits_zpow C e he na] at hm
  have huT : IsUnit (⟨u, hu.1⟩ : T) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff _).1 hu
  refine ⟨huT.unit, na, Subtype.ext ?_⟩
  rw [hm]
  simp

theorem exists_ne_zero_mem_allDivisorsIdeal_and_dvd {T : Subalgebra k KH} [IsLocalRing T] {m : ℕ} (πI : IdealSheaf k KH) (tr : Fin m → Set (Subalgebra k KH))
    (C : LogCoordinates T (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T)) (hC : IsPositiveOrthant C) (πT : T) (hπI : πI T = spanIn T {(πT : KH)})
    (e : Fin C.r → T) (he : ∀ l, (e l : KH) = C.boundaryEquation l) (hpr : ∀ l, Prime (e l)) :
    (∃ t0 : T, t0 ≠ 0 ∧ (t0 : KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal tr T) ∧
      ∀ l, ¬ e l ∣ πT → ∀ t : T, (t : KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal tr T → e l ∣ t := by
  classical
  obtain ⟨a₀, ha₀, hQ, hrad⟩ := C.bdry
  have hnn := (hC a₀).1 ha₀
  have hpos : ∀ l, 1 ≤ a₀ l := by
    intro l
    obtain ⟨n, hn⟩ := hQ _ (MonomialDegreeIdeal.single_mem_monoid C hC l)
    have h1 := (hC _).1 hn l
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same] at h1
    by_contra h2
    have h3 : a₀ l = 0 := by have := hnn l; omega
    rw [h3, smul_zero] at h1
    omega
  set na : Fin C.r → ℕ := fun j => (a₀ j).toNat with hna
  have hab : a₀ = fun j => ((na j : ℕ) : ℤ) := funext fun j => (Int.toNat_of_nonneg (hnn j)).symm
  have hna1 : ∀ l, na l ≠ 0 := fun l => by have := hpos l; simp only [hna]; omega
  set E0 : T := ∏ l, e l ^ na l with hE0
  have hE0v : (E0 : KH) = ((∏ i, C.e i ^ a₀ i : KHˣ) : KH) := by rw [hE0, coe_prod_pow_eq_prod_chartUnits_zpow C e he na, hab]
  rw [← hE0v] at hrad
  have hE0ne : E0 ≠ 0 := by
    intro h0
    have : ((∏ i, C.e i ^ a₀ i : KHˣ) : KH) = 0 := by rw [← hE0v, h0]; rfl
    exact Units.ne_zero _ this
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hE : (E0 : KH) ∈ radicalIn T (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T) := by
      rw [hrad]
      exact ⟨E0.2, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := hE
    have hbot0 : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T ⊆ {0} := by
      intro x hx
      have h0 : Submodule.span T {f | ∃ a ∈ πI T, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal tr T, f = a * b} = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨a, -, b, hb, rfl⟩
        have hbT : b ∈ T := hb.1
        have : (⟨b, hbT⟩ : T) = 0 := by
          by_contra hne
          exact hno _ hne hb
        have hb0 : b = 0 := congrArg Subtype.val this
        rw [hb0, mul_zero]
      have hx' : x ∈ Submodule.span T {f | ∃ a ∈ πI T, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal tr T, f = a * b} := hx
      rw [h0] at hx'
      exact (Submodule.mem_bot T).1 hx'
    have hbot : spanIn T (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T) ⊆ {0} := by
      intro x hx
      have h0 : Submodule.span T (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T) = ⊥ :=
        Submodule.span_eq_bot.2 (fun y hy => hbot0 hy)
      unfold spanIn at hx
      rw [h0] at hx
      exact hx
    have := hbot hn
    rw [Set.mem_singleton_iff, pow_eq_zero_iff'] at this
    exact hE0ne (Subtype.ext this.1)
  · intro l hl t ht
    have hg : (πT : KH) * t ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T := by
      refine Submodule.subset_span ⟨(πT : KH), ?_, (t : KH), ht, rfl⟩
      rw [hπI]
      exact Submodule.subset_span rfl
    have hr : (πT : KH) * t ∈ radicalIn T (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T) :=
      ⟨mul_mem πT.2 t.2, 1, by rw [pow_one]; exact Submodule.subset_span hg⟩
    rw [hrad] at hr
    obtain ⟨-, n, hn⟩ := hr
    have hn' : ((πT * t) ^ n : T) ∈ Ideal.span {E0} := by
      rw [← MonomialDegreeIdeal.coe_mem_spanIn_iff (k := k), Set.image_singleton]
      simpa using hn
    have hd : e l ∣ (πT * t) ^ n :=
      (dvd_unit_mul_prod_pow_of_ne_zero e 1 na (hna1 l)).trans (by simpa [hE0] using Ideal.mem_span_singleton.1 hn')
    have hd2 := (hpr l).dvd_of_dvd_pow hd
    exact ((hpr l).dvd_or_dvd hd2).resolve_left hl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates
