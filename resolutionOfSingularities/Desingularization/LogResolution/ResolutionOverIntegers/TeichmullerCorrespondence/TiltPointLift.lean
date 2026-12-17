import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting

universe u

theorem mem_span_singleton_pow_smul_top_iff_pow_dvd {O : Type u} [CommRing O] (ϖ x : O) (m : ℕ) :
    x ∈ (Ideal.span {ϖ} ^ m • ⊤ : Submodule O O) ↔ ϖ ^ m ∣ x := by
  rw [Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting
