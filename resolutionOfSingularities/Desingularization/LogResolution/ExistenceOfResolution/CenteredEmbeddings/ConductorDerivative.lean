import Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.PrimitiveElementCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.ConductorDerivative
section
section

open Polynomial IntermediateField

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.aeval_derivative_minpoly_mem_conductor {O S K L : Type*} [CommRing O] [IsDomain O]
    [IsIntegrallyClosed O] [CommRing S] [Field K] [Field L] [Algebra O S] [Algebra.IsIntegral O S]
    [Algebra O K] [IsFractionRing O K] [Algebra S L] [IsFractionRing S L] [Algebra K L]
    [Algebra O L] [IsScalarTower O K L] [IsScalarTower O S L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (a : S) (hprim : K⟮algebraMap S L a⟯ = ⊤) :
    aeval a (derivative (minpoly O a)) ∈ conductor O a := by
  intro b
  have hint : IsIntegral O (algebraMap S L a) :=
    (Algebra.IsIntegral.isIntegral (R := O) a).map (IsScalarTower.toAlgHom O S L)
  have hintK : IsIntegral K (algebraMap S L a) := hint.tower_top
  have hadj : Algebra.adjoin K {algebraMap S L a} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hintK.isAlgebraic, hprim,
      IntermediateField.top_toSubalgebra]
  have hdual := traceForm_dualSubmodule_adjoin O K hadj hint
  have hy : algebraMap S L b ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin O {algebraMap S L a})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hz' : IsIntegral O z := adjoin_le_integralClosure hint hz
    have hyz : IsIntegral O (algebraMap S L b * z) :=
      ((Algebra.IsIntegral.isIntegral (R := O) b).map (IsScalarTower.toAlgHom O S L)).mul hz'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := K) hyz)
  rw [hdual] at hy
  obtain ⟨w, hw, hwy⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hy
  have hp : minpoly K (algebraMap S L a) = (minpoly O a).map (algebraMap O K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hint,
      minpoly.algebraMap_eq (IsFractionRing.injective S L)]
  have hd : aeval (algebraMap S L a) (derivative (minpoly K (algebraMap S L a))) =
      algebraMap S L (aeval a (derivative (minpoly O a))) := by
    rw [hp, derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hne : aeval (algebraMap S L a) (derivative (minpoly K (algebraMap S L a))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K (algebraMap S L a)).aeval_derivative_ne_zero
      (minpoly.aeval K _)
  have hw' : algebraMap S L (aeval a (derivative (minpoly O a)) * b) = w := by
    rw [map_mul, ← hd, ← hwy, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hmap : Algebra.adjoin O {algebraMap S L a} =
      (Algebra.adjoin O {a}).map (IsScalarTower.toAlgHom O S L) := by
    rw [AlgHom.map_adjoin_singleton]; rfl
  rw [Subalgebra.mem_toSubmodule, hmap] at hw
  obtain ⟨u, hu, hue⟩ := hw
  have hu' : u = aeval a (derivative (minpoly O a)) * b :=
    IsFractionRing.injective S L (by rw [hw', ← hue]; rfl)
  rw [← hu']
  exact hu

end
end

end Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.ConductorDerivative
