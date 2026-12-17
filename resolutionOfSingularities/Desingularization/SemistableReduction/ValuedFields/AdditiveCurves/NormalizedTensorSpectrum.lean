import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GeometricConnectedness
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N']

theorem eq_one_tmul (hs : Function.Surjective (algebraMap C N)) (z : N ⊗[C] N') :
    ∃ b : N', z = (1 : N) ⊗ₜ b := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    obtain ⟨c, rfl⟩ := hs a
    refine ⟨c • b, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add z w hz hw =>
    obtain ⟨b, rfl⟩ := hz
    obtain ⟨b', rfl⟩ := hw
    exact ⟨b + b', by rw [TensorProduct.tmul_add]⟩

theorem primeSpectrum_subsingleton (hs : Function.Surjective (algebraMap C N)) :
    (specPair C N N').Subsingleton := by
  intro x hx y hy
  funext z
  obtain ⟨b, rfl⟩ := eq_one_tmul hs z
  rw [hx.2.2, hy.2.2]

noncomputable def toNormalized (hb : Function.Bijective (algebraMap C N)) : N ⊗[C] N' →ₐ[C] N' :=
  ((Algebra.TensorProduct.lid C N').toAlgHom).comp
    (Algebra.TensorProduct.map (AlgEquiv.ofBijective (Algebra.ofId C N) hb).symm.toAlgHom
      (AlgHom.id C N'))

theorem map_tmul (hb : Function.Bijective (algebraMap C N)) (c : C) (b : N') :
    toNormalized hb (algebraMap C N c ⊗ₜ b) = c • b := by
  have : (AlgEquiv.ofBijective (Algebra.ofId C N) hb).symm (algebraMap C N c) = c := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp [toNormalized, this]

theorem primeSpectrum_nonempty (hb : Function.Bijective (algebraMap C N)) : (specPair C N N').Nonempty := by
  refine ⟨fun z => ‖toNormalized hb z‖, fun a b => by simp, fun a b => by
    simpa using IsUltrametricDist.norm_add_le_max (toNormalized hb a) (toNormalized hb b), fun a b => ?_⟩
  obtain ⟨c, rfl⟩ := hb.2 a
  simp only
  rw [map_tmul, norm_smul, norm_algebraMap']

theorem isConnected_of_bijective (hb : Function.Bijective (algebraMap C N)) : _root_.IsConnected (specPair C N N') := by
  obtain ⟨x, hx⟩ := primeSpectrum_nonempty (N' := N') hb
  rw [(primeSpectrum_subsingleton hb.2).eq_singleton_of_mem hx]
  exact isConnected_singleton

end

theorem bijective_of_mem {C N : Type u} [Field C] [Field N] [Algebra C N] [IsAlgClosed C] (a : N)
    (ha : a ∈ Set.range (algebraMap C N))
    (hN : ∀ x : N, IsAlgebraic (IntermediateField.adjoin C {a}) x) :
    Function.Bijective (algebraMap C N) := by
  have hbot : IntermediateField.adjoin C {a} = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff]; exact ha
  have : Algebra.IsAlgebraic C (IntermediateField.adjoin C {a}) := by
    rw [hbot]; infer_instance
  have : Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) N := ⟨hN⟩
  have : Algebra.IsAlgebraic C N := Algebra.IsAlgebraic.trans C (IntermediateField.adjoin C {a}) N
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
