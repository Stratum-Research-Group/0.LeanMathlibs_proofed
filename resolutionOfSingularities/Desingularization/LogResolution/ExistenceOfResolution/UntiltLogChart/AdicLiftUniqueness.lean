import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartUniquenessConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdicLiftUniqueness
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdicLiftUniqueness.iInf_pow_eq_bot_of_isHausdorff {B : Type*} [CommRing B] (I : Ideal B) (h : IsHausdorff I B) :
    ⨅ i : ℕ, I ^ i = ⊥ := by
  have key := h.iInf_pow_smul
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using key

end

section

universe u w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUnique_lift_of_isAdicComplete (n : ℕ) (S : Type w) [CommRing S] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartLiftsUniquely.{u, w} n S := by
  intro C B _ I hC φ η₀ hη₀
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) ℤ) B := φ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have : IsAdicComplete I B := hC
  let f : S →ₐ[MvPolynomial (Fin n) ℤ] B ⧸ I :=
    { η₀ with
      commutes' := fun r => by
        change η₀ (C.τ r) = Ideal.Quotient.mk I (φ r)
        exact congrArg (fun g : MvPolynomial (Fin n) ℤ →+* B ⧸ I => g r) hη₀ }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom, ⟨?_, ?_⟩, ?_⟩
  · ext r
    · exact g.commutes _
    · exact g.commutes _
  · ext s
    exact congrArg (fun k : S →ₐ[MvPolynomial (Fin n) ℤ] B ⧸ I => k s) hg
  · rintro η ⟨h1, h2⟩
    let g' : S →ₐ[MvPolynomial (Fin n) ℤ] B :=
      { η with
        commutes' := fun r => by
          change η (C.τ r) = φ r
          exact congrArg (fun k : MvPolynomial (Fin n) ℤ →+* B => k r) h1 }
    have hgg : g' = g := by
      apply Algebra.FormallyUnramified.ext_of_iInf I
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdicLiftUniqueness.iInf_pow_eq_bot_of_isHausdorff I hC.toIsHausdorff)
      intro s
      have e1 : Ideal.Quotient.mk I (η s) = η₀ s :=
        congrArg (fun k : S →+* B ⧸ I => k s) h2
      have e2 : Ideal.Quotient.mk I (g s) = η₀ s :=
        congrArg (fun k : S →ₐ[MvPolynomial (Fin n) ℤ] B ⧸ I => k s) hg
      change Ideal.Quotient.mk I (η s) = Ideal.Quotient.mk I (g s)
      rw [e1, e2]
    ext s
    exact congrArg (fun k : S →ₐ[MvPolynomial (Fin n) ℤ] B => k s) hgg

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdicLiftUniqueness
