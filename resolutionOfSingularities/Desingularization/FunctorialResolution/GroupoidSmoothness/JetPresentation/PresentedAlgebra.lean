import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

namespace JetPresentation

variable {R : Type u} [CommRing R] (J : JetPresentation R)

def algebraRelations {Λ : Type u} [CommRing Λ] (σ : R →+* Λ) : Set (MvPolynomial (Fin J.rank) Λ) :=
  {z | (∃ i j, J.DegreesInRange i j ∧
      z = MvPolynomial.X i * MvPolynomial.X j - ∑ l, MvPolynomial.C (σ (J.mulCoeff i j l)) * MvPolynomial.X l) ∨
    z = ∑ l, MvPolynomial.C (σ (J.unitCoeff l)) * MvPolynomial.X l - 1}

abbrev PresentedAlgebra {Λ : Type u} [CommRing Λ] (σ : R →+* Λ) : Type u :=
  MvPolynomial (Fin J.rank) Λ ⧸ Ideal.span (J.algebraRelations σ)

end JetPresentation

abbrev BigradedData.TruncatedReesAlgebra {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (m : ℕ) : Type u :=
  Q.bigradedAlgebra ⧸ Ideal.map (algebraMap A Q.bigradedAlgebra) (Q.baseIdeal ^ m)

noncomputable def BigradedData.toTruncatedReesAlgebra {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [Algebra k A] (Q : BigradedData A K) {q m : ℕ} (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) : powerSubalgebra k Q.baseIdeal q →+* Q.TruncatedReesAlgebra m :=
  (Ideal.Quotient.lift (Q.baseIdeal ^ m) ((Ideal.Quotient.mk _).comp (algebraMap A Q.bigradedAlgebra))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))).comp κ.toRingHom

end Desingularization.FunctorialResolution.GroupoidSmoothness
