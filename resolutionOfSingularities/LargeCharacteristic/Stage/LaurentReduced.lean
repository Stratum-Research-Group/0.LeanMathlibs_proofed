import LargeCharacteristic.Stage.Basic

noncomputable section

namespace LargeCharacteristic

theorem laurentReduced_monoidAlgebra_isReduced {R : Type*} [CommRing R] [IsReduced R] {r : ℕ} :
    IsReduced (MonoidAlgebra R (Multiplicative (Fin r → ℤ))) := by
  refine ⟨fun x hx => ?_⟩
  ext m
  have hmem : x.coeff m ∈ nilradical R := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    have hPp : P.IsPrime := hP
    have : UniqueSums (Fin r → ℤ) := inferInstance
    have : IsDomain (MonoidAlgebra (R ⧸ P) (Multiplicative (Fin r → ℤ))) := inferInstance
    have h1 : IsNilpotent (MonoidAlgebra.mapRingHom (Multiplicative (Fin r → ℤ))
        (Ideal.Quotient.mk P) x) := hx.map _
    have h2 := congrArg (fun y => y.coeff m) h1.eq_zero
    simp only [MonoidAlgebra.coeff_mapRingHom] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h2)
  rw [nilradical_eq_zero] at hmem
  simpa using hmem

theorem laurentReduced_laurent_isReduced {R : Type*} [CommRing R] [IsReduced R] {r : ℕ} :
    IsReduced (Laurent R r) := by
  have := laurentReduced_monoidAlgebra_isReduced (R := R) (r := r)
  exact isReduced_of_injective (AddMonoidAlgebra.toMultiplicative R (Fin r → ℤ))
    (AddMonoidAlgebra.toMultiplicative R (Fin r → ℤ)).injective

theorem laurentReduced_algebra_isReduced {R : Type*} [CommRing R] [IsReduced R] {r : ℕ}
    (st : AffineStage R r) : IsReduced st.algebra := by
  have := laurentReduced_laurent_isReduced (R := R) (r := r)
  exact isReduced_of_injective st.algebra.val Subtype.val_injective

end LargeCharacteristic

end
