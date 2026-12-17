import Foliation.Curves.GlobalStep.TwistedDerivPowerIdealExists

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra Statement.CompleteModels

universe u

theorem derivationBracketIdealsExist_of_rootScaledDerivationPreservesKummerNormalisation (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) : DerivationBracketIdealsExist.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV m hm hG a ha
  refine ⟨fun L _ _ _ _ ch r' f hgen j i => kummerChart_pow_iterate_mem h1 hX hW hV ch (hgen.1 ⟨i, rfl⟩) j,
    ⟨derivPowerClosureIdeal D X W V m a, isBracketPowerFamily_derivPowerClosureIdeal hEx hSp h1 hX hW hV hm hG ha⟩,
    fun Iτ hIτ hp => ⟨twistedDerivPowerClosureIdeal D X W V m a Iτ, isTwistedBracketPower_twistedDerivPowerClosureIdeal hEx hSp h1 hX hW hV hm hG ha hIτ hp⟩⟩

end Foliation.Curves.GlobalStep
