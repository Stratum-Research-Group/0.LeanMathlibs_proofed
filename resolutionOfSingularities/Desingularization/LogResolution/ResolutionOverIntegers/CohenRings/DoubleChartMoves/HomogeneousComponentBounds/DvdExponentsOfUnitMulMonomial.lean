import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm.prime_of_isPrimeElementIn {R : Subalgebra k K} {y : K} (hy : ClosedUnitBall.IsPrimeElementIn R y) (hnu : ¬ IsUnitIn R y) :
    Prime (⟨y, hy.1⟩ : R) := by
  obtain ⟨hyR, hy0, hpr⟩ := hy
  refine ⟨fun h => hy0 (congrArg Subtype.val h), fun h => hnu ?_, ?_⟩
  · obtain ⟨w, hw⟩ := h.exists_right_inv
    have e : y * (w : K) = 1 := congrArg Subtype.val hw
    refine ⟨hyR, hy0, ?_⟩
    have hinv : y⁻¹ = (w : K) := by
      rw [eq_comm]
      exact eq_inv_of_mul_eq_one_right e
    rw [hinv]
    exact w.2
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    have e : a * b = (c : K) * y := by
      have h2 := congrArg Subtype.val hc
      simp only [MulMemClass.mk_mul_mk] at h2
      rw [h2]
      simp [mul_comm]
    rcases hpr a ha b hb ⟨c, c.2, e⟩ with ⟨d, hd, hde⟩ | ⟨d, hd, hde⟩
    · left
      exact ⟨⟨d, hd⟩, Subtype.ext (by simp [hde, mul_comm])⟩
    · right
      exact ⟨⟨d, hd⟩, Subtype.ext (by simp [hde, mul_comm])⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm.not_dvd_of_not_exists_mul {R : Subalgebra k K} {y z : K} (hy : y ∈ R) (hz : z ∈ R) (h : ¬ ∃ c ∈ R, z = c * y) :
    ¬ (⟨y, hy⟩ : R) ∣ ⟨z, hz⟩ := by
  rintro ⟨c, hc⟩
  refine h ⟨c, c.2, ?_⟩
  have h2 := congrArg Subtype.val hc
  simp at h2
  rw [h2, mul_comm]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm.dvdExponentsOfPowEqUnitMulMonomial : DvdExponentsOfPowEqUnitMulMonomial.{u} := by
  intro k K _ _ _ R n x xs α t u r hr hx hP hnu hnd hα ht hu he
  classical
  have key : ∀ i, ∃ g : ℕ, r * g = α i := by
    intro i
    by_cases hi : i ∈ xs
    swap
    · exact ⟨0, by simp [hα i hi]⟩
    set p : R := ⟨x i, hx i⟩
    have hp : Prime p := prime_of_isPrimeElementIn (hP i hi) (hnu i hi)
    set X : Fin n → R := fun l => ⟨x l, hx l⟩
    have hE : (⟨t, ht⟩ : R) ^ r = (⟨u, hu.1⟩ : R) * ∏ l, X l ^ α l := by
      apply Subtype.ext
      simp [X, he]
    have hU : IsUnit (⟨u, hu.1⟩ : R) :=
      ⟨⟨_, (⟨u⁻¹, hu.2.2⟩ : R), Subtype.ext (by simp [mul_inv_cancel₀ hu.2.1]),
        Subtype.ext (by simp [inv_mul_cancel₀ hu.2.1])⟩, rfl⟩
    have h1 := emultiplicity_pow (a := (⟨t, ht⟩ : R)) hp (k := r)
    rw [hE, emultiplicity_mul hp, emultiplicity_of_isUnit_right hp.not_isUnit hU, zero_add,
      Finset.emultiplicity_prod hp, Finset.sum_eq_single i] at h1
    · rw [show X i = p from rfl, emultiplicity_pow_self_of_prime hp] at h1
      have hfin : emultiplicity p (⟨t, ht⟩ : R) ≠ ⊤ := by
        intro htop
        rw [htop] at h1
        have htt : (r : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by exact_mod_cast hr.ne')
        rw [htt] at h1
        exact ENat.natCast_ne_top _ h1
      obtain ⟨g, hg⟩ := ENat.ne_top_iff_exists.1 hfin
      refine ⟨g, ?_⟩
      rw [← hg] at h1
      exact_mod_cast h1.symm
    · intro l _ hli
      by_cases hl : l ∈ xs
      · rw [emultiplicity_pow hp,
          emultiplicity_eq_zero.2 (not_dvd_of_not_exists_mul (hx i) (hx l) (hnd i hi l hl hli)), mul_zero]
      · simp [hα l hl, emultiplicity_of_one_right hp.not_isUnit]
    · intro h
      exact absurd (Finset.mem_univ i) h
  choose γ hγ using key
  exact ⟨γ, hγ⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm
