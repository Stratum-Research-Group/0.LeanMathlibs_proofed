import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.WeaklyRegularTuple
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowersDefs
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.WeaklyRegularTuples
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.WeaklyRegularOfHeightEqLength
namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.ParameterSystemQuasiRegular
noncomputable section

section

universe u

open MvPolynomial IsLocalRing

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.height_span_range_eq_of_dim_eq {O : Type u} [CommRing O] [IsRegularLocalRing O] (c : ℕ) (γ : Fin c → O)
    (hdim : ringKrullDim O = c) (hγ : ∀ i, γ i ∈ maximalIdeal O)
    (hsop : ∃ N : ℕ, maximalIdeal O ^ N ≤ Ideal.span (Set.range γ)) :
    (Ideal.span (Set.range γ)).height = c := by
  obtain ⟨N, hN⟩ := hsop
  have hle : Ideal.span (Set.range γ) ≤ maximalIdeal O :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hγ i)
  have hm : (maximalIdeal O).height = c := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
    rw [hdim] at h
    exact_mod_cast h
  apply le_antisymm
  · rw [← hm]
    exact Ideal.height_mono hle
  · rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun P hP => ?_
    have hPp : P.IsPrime := hP.1.1
    have hmP : maximalIdeal O ≤ P := Ideal.IsPrime.le_of_pow_le (hN.trans hP.1.2)
    have e : P = maximalIdeal O :=
      ((maximalIdeal.isMaximal O).eq_of_le hPp.ne_top hmP).symm
    rw [e, hm]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.parameterSystem_isQuasiRegular : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.ParameterSystemIsQuasiRegular.{u} := by
  intro O _ _ c γ hdim hγ hsop n F hF hev d
  have hmem : ∀ x ∈ List.ofFn γ, x ∈ maximalIdeal O := fun x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' γ x).mp hx
    exact hγ i
  have e : Ideal.ofList (List.ofFn γ) = Ideal.span (Set.range γ) := by
    simp only [Ideal.ofList]
    congr 1
    ext x
    exact List.mem_ofFn' γ x
  have hht : (Ideal.ofList (List.ofFn γ)).height = (List.ofFn γ).length := by
    rw [e, List.length_ofFn]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.height_span_range_eq_of_dim_eq c γ hdim hγ hsop
  have hreg := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.isWeaklyRegularOfHeightOfListEqLength O (List.ofFn γ) hmem hht
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isQuasiRegular_of_isWeaklyRegularTuple c γ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.isWeaklyRegularTuple_of_isWeaklyRegular_ofFn γ hreg) n F hF hev
  exact (mem_map_C_iff.mp h) d

end

end

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.ParameterSystemQuasiRegular
