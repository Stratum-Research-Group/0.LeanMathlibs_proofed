import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.Curves.LocalToGlobal.RegularLocalAndHenselizationFacts
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem ft_subset_oSharp_of_isStdRg (hS : S.IsStandardRings) : (S.liftField : Set E) ⊆ S.kummerNormalization := fun _ h => o_le_oSharp_of_isStdRg hS (ft_subset_O_of_isStdRg hS h)

theorem algebraicIndependent_param_liftField_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) : AlgebraicIndependent S.liftField S.regularParams := by
  obtain ⟨hreg, hspan, hdim⟩ := hS.kummerNormalization_regular
  let φ : S.liftField →+* S.kummerNormalization :=
    { toFun := fun a => ⟨a, ft_subset_oSharp_of_isStdRg hS a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra S.liftField S.kummerNormalization := φ.toAlgebra
  let x : Fin S.dim → S.kummerNormalization := fun i => ⟨S.regularParams i, hS.regularParams_mem i⟩
  have hx : Ideal.span (Set.range x) = @IsLocalRing.maximalIdeal S.kummerNormalization _ hreg.toIsLocalRing := by
    rw [← hspan]
    congr 1
    ext a
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi.symm⟩
  have hind : AlgebraicIndependent S.liftField x := hReg S.liftField S.kummerNormalization S.dim x hx hdim
  let f : S.kummerNormalization →ₐ[S.liftField] E :=
    { toFun := fun a => a
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun a b h => Subtype.ext h
  have h2 := hind.map' hf
  have e : (⇑f ∘ x) = S.regularParams := by funext i; rfl
  rw [e] at h2
  exact h2

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
