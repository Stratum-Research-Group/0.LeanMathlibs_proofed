import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
universe u

namespace FiniteTranscendenceDegree

theorem trdeg_lt_alephZero_of_isNormalAffineChart {k L : Type u} [CommRing k] [Field L] [Algebra k L] (A : Subalgebra k L)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : Algebra.trdeg k L < Cardinal.aleph0 := by
  obtain ⟨⟨t, ht⟩, hq, -⟩ := hA
  have : Algebra.IsAlgebraic (Algebra.adjoin k (t : Set L)) L := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hq x
    rw [ht]
    refine ⟨Polynomial.C (⟨b, hb⟩ : A) * Polynomial.X - Polynomial.C (⟨a, ha⟩ : A), ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun q => Polynomial.coeff q 1) h
      simp at h1
      exact hb0 (by simpa using congrArg Subtype.val h1)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change b * (a / b) - a = 0
      rw [mul_div_cancel₀ a hb0, sub_self]
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (t : Set L)).trans_lt
    (Cardinal.mk_coe_finset.trans_lt Cardinal.natCast_lt_aleph0)

end FiniteTranscendenceDegree

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
