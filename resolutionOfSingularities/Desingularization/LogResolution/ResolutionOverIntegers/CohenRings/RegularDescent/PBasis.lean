import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.AdicLiftingCounterexample
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.RegularParametersPBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.PowerSeriesStrictLogChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Finset

namespace PBasisSumCriteria

variable {p : ℕ} [hp : Fact p.Prime]

theorem forall_sum_eq_zero_iff_forall_pow_sum_eq_zero {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (v : ι → R) (P : Set R)
    (hP : ∀ x, x ∈ P ↔ ∃ y, y ^ p = x) :
    (∀ g : ι → P, ∑ i, (g i : R) * v i = 0 → ∀ i, (g i : R) = 0) ↔
      ∀ a : ι → R, ∑ i, a i ^ p * v i = 0 → ∀ i, a i ^ p = 0 := by
  constructor
  · intro h a ha i
    exact h (fun i => ⟨a i ^ p, (hP _).2 ⟨a i, rfl⟩⟩) ha i
  · intro h g hg i
    choose a ha using fun i => (hP _).1 (g i).2
    have h1 : ∑ i, a i ^ p * v i = 0 := by simp_rw [ha]; exact hg
    have := h a h1 i
    rw [ha] at this
    exact this

theorem forall_exists_sum_iff_forall_exists_pow_sum {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (v : ι → R) (P : Set R)
    (hP : ∀ x, x ∈ P ↔ ∃ y, y ^ p = x) :
    (∀ r : R, ∃ g : ι → P, ∑ i, (g i : R) * v i = r) ↔
      ∀ r : R, ∃ c : ι → R, r = ∑ i, c i ^ p * v i := by
  constructor
  · intro h r
    obtain ⟨g, hg⟩ := h r
    choose a ha using fun i => (hP _).1 (g i).2
    exact ⟨a, by rw [← hg]; simp_rw [ha]⟩
  · intro h r
    obtain ⟨c, hc⟩ := h r
    exact ⟨fun i => ⟨c i ^ p, (hP _).2 ⟨c i, rfl⟩⟩, hc.symm⟩

end PBasisSumCriteria

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisSumCriteria

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasisOfRing_iff_isPBasis {R : Type*} [CommRing R] {d : ℕ} (t : Fin d → R) :
    IsPBasisOfRing p t ↔ PBasisUniqueLifting.IsPBasis R p t := Iff.rfl

theorem isFreePBasis_iff_isPBasisOverPthPowers {R : Type*} [CommRing R] [CharP R p] {d : ℕ} (t : Fin d → R) :
    PBasisUniqueLifting.IsFreePBasis R p t ↔ RegularParametersPBasis.IsPBasisOverPthPowers p t := by
  have hP : ∀ x, x ∈ ((frobenius R p).range : Set R) ↔ ∃ y, y ^ p = x := by
    intro x; simp [frobenius_def]
  have hm : ∀ α : Fin d → Fin p, PBasisUniqueLifting.monomial t (PBasisUniqueLifting.toExponents α) = RegularParametersPBasis.monomial p t α := fun _ => rfl
  have hI := forall_sum_eq_zero_iff_forall_pow_sum_eq_zero (p := p) (RegularParametersPBasis.monomial p t) _ hP
  have hS := forall_exists_sum_iff_forall_exists_pow_sum (p := p) (RegularParametersPBasis.monomial p t) _ hP
  unfold PBasisUniqueLifting.IsFreePBasis RegularParametersPBasis.IsPBasisOverPthPowers
  simp_rw [hm]
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨Fintype.linearIndependent_iff.2 fun g hg i => ?_, Submodule.eq_top_iff'.2 fun r => ?_⟩
    · have hg' : ∑ i, (g i : R) * RegularParametersPBasis.monomial p t i = 0 := by simpa [Subring.smul_def] using hg
      exact Subtype.ext (hI.2 hi g hg' i)
    · obtain ⟨g, hg⟩ := hS.2 hs r
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨g, by simpa [Subring.smul_def] using hg⟩
  · rintro ⟨hi, hs⟩
    refine ⟨hS.1 fun r => ?_, hI.1 fun g hg i => ?_⟩
    · obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Submodule.eq_top_iff'.1 hs r)
      exact ⟨g, by simpa [Subring.smul_def] using hg⟩
    · have := Fintype.linearIndependent_iff.1 hi g (by simpa [Subring.smul_def] using hg) i
      simp [this]

theorem isPBasisOfRing_iff_isPBasisOverPthPowers {R : Type*} [CommRing R] [CharP R p] {d : ℕ} (t : Fin d → R) :
    IsPBasisOfRing p t ↔ Function.Injective (frobenius R p) ∧ RegularParametersPBasis.IsPBasisOverPthPowers p t := by
  rw [isPBasisOfRing_iff_isPBasis, PBasisUniqueLifting.isPBasis_iff, isFreePBasis_iff_isPBasisOverPthPowers]

theorem isPBasisOverPthPowers_of_isPBasisOfRing {R : Type*} [CommRing R] [CharP R p] {d : ℕ} {t : Fin d → R}
    (ht : IsPBasisOfRing p t) : RegularParametersPBasis.IsPBasisOverPthPowers p t :=
  ((isPBasisOfRing_iff_isPBasisOverPthPowers t).1 ht).2

theorem isFreePBasis_iff_isPBasis {κ : Type u} [Field κ] [CharP κ p] {e : ℕ} (s : Fin e → κ) :
    PBasisUniqueLifting.IsFreePBasis κ p s ↔ IsPBasis p s := by
  have hP : ∀ x, x ∈ ((frobenius κ p).fieldRange : Set κ) ↔ ∃ y, y ^ p = x := by
    intro x; simp [frobenius_def]
  have hI := forall_sum_eq_zero_iff_forall_pow_sum_eq_zero (p := p) (fun a : Fin e → Fin p => ∏ i, s i ^ (a i : ℕ)) _ hP
  have hS := forall_exists_sum_iff_forall_exists_pow_sum (p := p) (fun a : Fin e → Fin p => ∏ i, s i ^ (a i : ℕ)) _ hP
  unfold PBasisUniqueLifting.IsFreePBasis IsPBasis
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨Fintype.linearIndependent_iff.2 fun g hg i => ?_, Submodule.eq_top_iff'.2 fun r => ?_⟩
    · have hg' : ∑ i, (g i : κ) * (fun a : Fin e → Fin p => ∏ i, s i ^ (a i : ℕ)) i = 0 := by
        simpa [Subfield.smul_def] using hg
      exact Subtype.ext (hI.2 hi g hg' i)
    · obtain ⟨g, hg⟩ := hS.2 hs r
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨g, by simpa [Subfield.smul_def] using hg⟩
  · rintro ⟨hi, hs⟩
    refine ⟨hS.1 fun r => ?_, hI.1 fun g hg i => ?_⟩
    · obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Submodule.eq_top_iff'.1 hs r)
      exact ⟨g, by simpa [Subfield.smul_def] using hg⟩
    · have := Fintype.linearIndependent_iff.1 hi g (by simpa [Subfield.smul_def] using hg) i
      simp [this]

theorem isPBasis_iff_isPBasisOfRing {κ : Type u} [Field κ] [CharP κ p] {e : ℕ} (s : Fin e → κ) :
    IsPBasis p s ↔ IsPBasisOfRing p s := by
  rw [isPBasisOfRing_iff_isPBasis, PBasisUniqueLifting.isPBasis_iff, isFreePBasis_iff_isPBasis]
  exact ⟨fun h => ⟨(frobenius κ p).injective, h⟩, fun h => h.2⟩

theorem isPBasisOfRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {d : ℕ} (t : Fin d → A)
    (t' : Fin d → B) (ht : ∀ i, e (t i) = t' i) (h : IsPBasisOfRing p t') : IsPBasisOfRing p t :=
  PowerSeriesStrictLogChart.isPBasis_of_ringEquiv e t t' ht h

theorem isPBasisOfRing_map_ringEquiv_iff {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {d : ℕ} (t : Fin d → A) :
    IsPBasisOfRing p (fun i => e (t i)) ↔ IsPBasisOfRing p t :=
  ⟨isPBasisOfRing_of_ringEquiv e t _ (fun _ => rfl),
    isPBasisOfRing_of_ringEquiv e.symm (fun i => e (t i)) t (fun i => by simp)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
