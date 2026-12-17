import Mathlib

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
namespace InitialFrames
universe u

theorem ringKrullDim_le_of_isIntegral (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] [FaithfulSMul R A] : ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨⟨P, hP⟩⟩ := Ideal.nonempty_primesOver (S := A) l.head.asIdeal
  have := hP.1
  have := hP.2
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

theorem exists_trdeg_eq_le_ringKrullDim (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ s : ℕ, Algebra.trdeg k A = s ∧ (s : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨fun a => hfin.to_isIntegral a⟩
  refine ⟨s, ?_, ?_⟩
  · rw [← trdeg_add_eq k (MvPolynomial (Fin s) k) (A := A), MvPolynomial.trdeg_of_isDomain,
      _root_.trdeg_eq_zero]
    simp
  · refine le_trans (le_of_eq ?_) (ringKrullDim_le_of_isIntegral (MvPolynomial (Fin s) k) A)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp

end InitialFrames
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
