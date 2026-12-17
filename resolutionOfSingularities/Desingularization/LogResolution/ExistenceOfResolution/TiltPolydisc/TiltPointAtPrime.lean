import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.UltrametricSeminormAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UltrametricSeminormMembership
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointAtPrime
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_tilt_point_at_prime (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime V := by
  intro _hac hF1 n S' _ C' q q₀ hq hq₀ hle hp hx hxs
  classical
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S' := C'.τ.toAlgebra
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S' := C'.eft
  have : IsScalarTower ℤ (MvPolynomial (Fin n) ℤ) S' := inferInstance
  have : Algebra.EssFiniteType ℤ S' := Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n) ℤ) S'
  have : IsNoetherianRing S' := IsLocalization.isNoetherianRing (Algebra.EssFiniteType.submonoid ℤ S') S'
    (Algebra.FiniteType.isNoetherianRing ℤ _)
  have hσ := (Algebra.essFiniteType_cond_iff ℤ S' (Algebra.EssFiniteType.finset ℤ S')).1
    (Algebra.EssFiniteType.isLocalization ℤ S')
  have hne : q₀ ≠ ⊤ := hq₀.ne_top
  have : IsDomain (S' ⧸ q₀) := Ideal.Quotient.isDomain q₀
  let Q := q.map (Ideal.Quotient.mk q₀)
  have hmemQ : ∀ s, Ideal.Quotient.mk q₀ s ∈ Q ↔ s ∈ q := fun s => Ideal.mem_quotient_iff_mem hle
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hle)
  have hxal0 : (∏ l, C'.coord l ^ C'.α l) ∉ q₀ := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    by_cases hi' : i ∈ C'.xs
    · exact hxs i hi' (hq₀.mem_of_pow_mem _ hi)
    · rw [C'.α_zero i hi', pow_zero] at hi
      exact hne ((Ideal.eq_top_iff_one _).2 hi)
  have hmk0 : Ideal.Quotient.mk q₀ (∏ l, C'.coord l ^ C'.α l) ≠ 0 := fun h =>
    hxal0 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hQ0 : Q ≠ ⊥ := fun h => hmk0 (by
    have := (hmemQ _).2 hx
    rwa [h, Ideal.mem_bot] at this)
  obtain ⟨w, hw, hw1, hw0, hwQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UltrametricSeminormAtPrime.exists_isMulUltrametricSeminorm_lt_one_iff_mem Q hQ0
  let σD : Finset (S' ⧸ q₀) := (Algebra.EssFiniteType.finset ℤ S').image (Ideal.Quotient.mk q₀)
  have hmap : ∀ y ∈ Algebra.adjoin ℤ ((Algebra.EssFiniteType.finset ℤ S' : Finset S') : Set S'),
      Ideal.Quotient.mk q₀ y ∈ Algebra.adjoin ℤ (σD : Set (S' ⧸ q₀)) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by simp only [σD, Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    | algebraMap m =>
      rw [eq_intCast, map_intCast]
      exact Subalgebra.intCast_mem _ m
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hσD : ∀ x : S' ⧸ q₀, ∃ t ∈ Algebra.adjoin ℤ (σD : Set (S' ⧸ q₀)), IsUnit t ∧
      x * t ∈ Algebra.adjoin ℤ (σD : Set (S' ⧸ q₀)) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨t, ht, hu, hxt⟩ := hσ x
    exact ⟨Ideal.Quotient.mk q₀ t, hmap t ht, hu.map _, by rw [← map_mul]; exact hmap _ hxt⟩
  have hpD : ((p : ℕ) : S' ⧸ q₀) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk q₀), Ideal.Quotient.eq_zero_iff_mem]; exact hp
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.exists_ringHom_realizing_seminorm V hF1 σD hσD hpD w hw hw1
  have hv : ∀ s, V.v ((η.comp (Ideal.Quotient.mk q₀)) s) = w (Ideal.Quotient.mk q₀ s) := fun s => hη _
  have hxal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' (η.comp (Ideal.Quotient.mk q₀)) = (η.comp (Ideal.Quotient.mk q₀)) (∏ l, C'.coord l ^ C'.α l) := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  refine ⟨η.comp (Ideal.Quotient.mk q₀), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have h1 := hv (∏ l, C'.coord l ^ C'.α l)
    rw [← hxal, h, map_zero] at h1
    exact hmk0 ((hw0 _).1 h1.symm)
  · rw [hxal, hv, hwQ, hmemQ]; exact hx
  · intro s hs
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hs, map_zero]
  · intro s
    rw [hv, hwQ, hmemQ]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointAtPrime
