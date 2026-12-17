import Desingularization.LogResolution.HahnFieldEmbeddings.HenselizationPresentation
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem existsRingHomOfPresentedFunctions {k Ω : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] : IdentityPrinciple.ExistsRingHomOfPresentedFunctions.{u} k Ω := fun κ A hA hI g S hl hκ hHs χ hχ =>
  RelativeHenselization.exists_algHom_adjoin_of_eval_eq_zero κ A hA hI.1 hI.2.1 hI.2.2 g S hl hκ hHs χ hχ

end Desingularization.LogResolution.AdditiveWords
