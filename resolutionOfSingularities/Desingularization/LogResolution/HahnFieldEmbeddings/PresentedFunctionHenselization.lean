import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.HenselizationRestriction
open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_isPresentedFunctionWithResidue_of_mem_henselizationOver [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (hL : IsValuedFunctionFieldOverGround κg L)
    (e : ℕ) {z : Ω} (hz : z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) (hx1 : ‖z‖ = 1) :
    ∃ c : (Desingularization.restrict (normValuation Ω) L).integer, Desingularization.restrict (normValuation Ω) L (c : L) = 1 ∧
      ∃ g : (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) L).integer →+* Ω) → Ω,
      IsPresentedFunctionWithResidue (PushedBall.groundPolynomial (PushedBall.groundComapSubfield κg L) (Desingularization.restrict (normValuation Ω) L).integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e) g
        (MvPolynomial.C c) ∧
      ∀ (P : L →ₐ[k] Ω) (s : Fin e → Ω) (j : Ω →+* Ω), (∀ z, ‖j z‖ = ‖z‖) → (∀ z : L, j z = P z) →
          g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s) = j z :=
  RelativeHenselization.exists_isPresentedFunctionWithResidue_of_mem hL.1.isFFiniteSubfield hL.1.mem_of_mem_ground hL.1.norm_le_one hL.2 e hz hx1

end Desingularization.LogResolution.AdditiveWords.GaussExtension
