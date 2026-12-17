import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.KaehlerCotangentCharZero
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open IsLocalRing MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.JacobianCriterionCharZero

theorem jacobianCriterion_of_charZero : CotangentIndependentIffJacobianMinorCharZero := by
  intro N c F z _ hF hz
  set B := Localization.AtPrime z
  constructor
  · rintro ⟨h, hli⟩
    let π : IntMvPolynomial N →+* ResidueField B := (residue B).comp (algebraMap (IntMvPolynomial N) B)
    let M : Matrix (Fin c) (Fin N) (ResidueField B) := Matrix.of fun j i => π (pderiv i (F j))
    have hrow : LinearIndependent (ResidueField B) M.row := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      choose b hb using fun j => residue_surjective (R := B) (a j)
      have hsum : ∀ i, ∑ j, residue B (b j) * residue B (algebraMap _ B (pderiv i (F j))) = 0 := by
        intro i
        have := congrFun ha i
        simpa [M, π, hb, Matrix.row, Finset.sum_apply] using this
      have hy := one_tmul_D_sum_eq_zero (R := ℤ) F b h hsum
      have hym : ∑ j, b j * algebraMap _ B (F j) ∈ maximalIdeal B :=
        Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h j)
      have hsq := mem_maximalIdeal_sq_of_tmul_D_eq_zero z hz _ hym hy
      have h0 : (maximalIdeal B).toCotangent ⟨_, hym⟩ = 0 := (Ideal.toCotangent_eq_zero _ _).mpr hsq
      have h1 : (maximalIdeal B).toCotangent ⟨_, hym⟩ =
          ∑ j, a j • (maximalIdeal B).toCotangent ⟨_, h j⟩ := by
        have e : (⟨_, hym⟩ : maximalIdeal B) = ∑ j, b j • (⟨_, h j⟩ : maximalIdeal B) := by
          ext; simp [smul_eq_mul]; rfl
        rw [e, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← hb j, ← ResidueField.algebraMap_eq, algebraMap_smul]
      exact (Fintype.linearIndependent_iff.mp hli) a (h1 ▸ h0)
    obtain ⟨s, hs⟩ := exists_det_submatrix_ne_zero_of_linearIndependent M hrow
    refine ⟨s, fun hmem => hs ?_⟩
    have e : (Matrix.of fun j k => M j (s k)) = π.mapMatrix (Matrix.of fun j k => pderiv (s k) (F j)) := by
      ext; simp [M]
    rw [e, ← RingHom.map_det]
    change residue B (algebraMap _ B _) = 0
    rw [residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff B z]
    exact hmem
  · rintro ⟨s, hs⟩
    have hr : ∀ j, algebraMap (IntMvPolynomial N) B (F j) ∈ maximalIdeal B := fun j =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B z _).mpr (hF j)
    refine ⟨hr, ?_⟩
    classical
    refine Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.linearIndependent_toCotangent_of_det_pderiv_notMem F s z hF ?_ hr
    have e : (Matrix.of fun k j => pderiv (s k) (F j)) = (Matrix.of fun j k => pderiv (s k) (F j)).transpose := rfl
    rwa [e, Matrix.det_transpose]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
