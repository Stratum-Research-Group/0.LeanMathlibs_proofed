import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AbsoluteValueCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CompletedAlgebraicClosure

open NNReal

variable {N : ℕ} (w : MvPolynomial (Fin N) ℤ → ℝ≥0) (hw : IsMulUltrametricSeminorm w)

noncomputable def mapCompletedFrac : MvPolynomial (Fin N) ℤ →+* CompletedFrac w hw :=
  (UniformSpace.Completion.coeRingHom : FracSuppQuot w hw →+* CompletedFrac w hw).comp (mapFracSuppQuot w hw)

theorem norm_mapCompletedFrac (g : MvPolynomial (Fin N) ℤ) : ‖mapCompletedFrac w hw g‖ = w g := by
  show ‖((mapFracSuppQuot w hw g : FracSuppQuot w hw) : CompletedFrac w hw)‖ = w g
  rw [UniformSpace.Completion.norm_coe, norm_mapFracSuppQuot]

variable [hf : Fact (∃ g, 0 < w g ∧ w g < 1)]

noncomputable instance instNontriviallyNormedFieldCompletedFrac : NontriviallyNormedField (CompletedFrac w hw) where
  __ : NormedField (CompletedFrac w hw) := inferInstance
  non_trivial := by
    obtain ⟨g, h0, h1⟩ := hf.out
    refine ⟨(mapCompletedFrac w hw g)⁻¹, ?_⟩
    rw [norm_inv, norm_mapCompletedFrac]
    exact (one_lt_inv₀ (by exact_mod_cast h0)).2 (by exact_mod_cast h1)

abbrev AlgClosureOfCompletion := AlgebraicClosure (CompletedFrac w hw)

noncomputable instance instNormedFieldAlgClosureOfCompletion : NormedField (AlgClosureOfCompletion w hw) := spectralNorm.normedField (CompletedFrac w hw) (AlgClosureOfCompletion w hw)

theorem norm_eq_spectralNorm (x : AlgClosureOfCompletion w hw) : ‖x‖ = spectralNorm (CompletedFrac w hw) (AlgClosureOfCompletion w hw) x := rfl

theorem norm_algebraMap_algClosureOfCompletion (k : CompletedFrac w hw) : ‖algebraMap (CompletedFrac w hw) (AlgClosureOfCompletion w hw) k‖ = ‖k‖ := by
  rw [norm_eq_spectralNorm, spectralNorm_extends]

instance instIsUltrametricDistAlgClosureOfCompletion : IsUltrametricDist (AlgClosureOfCompletion w hw) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := CompletedFrac w hw) (L := AlgClosureOfCompletion w hw))

abbrev CompletedAlgClosure := UniformSpace.Completion (AlgClosureOfCompletion w hw)

instance instIsUltrametricDistCompletedAlgClosure : IsUltrametricDist (CompletedAlgClosure w hw) := IsUltrametricDist.of_normedAlgebra (AlgClosureOfCompletion w hw)

noncomputable def mapCompletedAlgClosure : MvPolynomial (Fin N) ℤ →+* CompletedAlgClosure w hw :=
  (UniformSpace.Completion.coeRingHom : AlgClosureOfCompletion w hw →+* CompletedAlgClosure w hw).comp
    ((algebraMap (CompletedFrac w hw) (AlgClosureOfCompletion w hw)).comp (mapCompletedFrac w hw))

theorem norm_mapCompletedAlgClosure (g : MvPolynomial (Fin N) ℤ) : ‖mapCompletedAlgClosure w hw g‖ = w g := by
  show ‖((algebraMap (CompletedFrac w hw) (AlgClosureOfCompletion w hw) (mapCompletedFrac w hw g) : AlgClosureOfCompletion w hw) : CompletedAlgClosure w hw)‖ = w g
  rw [UniformSpace.Completion.norm_coe, norm_algebraMap_algClosureOfCompletion, norm_mapCompletedFrac]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CompletedAlgebraicClosure
