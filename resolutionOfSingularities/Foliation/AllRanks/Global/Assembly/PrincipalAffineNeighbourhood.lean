import Foliation.AllRanks.Global.Assembly.BoundaryPreservedOnStableChart
import Foliation.AllRanks.Global.Assembly.LocallyPrincipalNearFiniteSet

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem principalAffineNeighbourhoodExists : PrincipalAffineNeighbourhoodExists.{u} := by
  intro R hR P k _ _ E _ _ D hD f hf _ hP _ U hU T hT hTU
  have hG := principalizationOfResolvedSpec_good R hR P k D hD f hf hP
  haveI := hG.smooth
  haveI : IsLocallyNoetherian (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top :=
    LocallyOfFiniteType.isLocallyNoetherian ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫
      ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D))
  have hL : ∀ I ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors, ∀ x : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top,
      ∃ (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.affineOpens) (g : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V.1)),
        x ∈ V.1 ∧ I.ideal V = Ideal.span {g} := by
    intro I hI x
    obtain ⟨V, g, hxV, -, hV⟩ := (hG.snc.1 I hI).1 x
    exact ⟨V, g, hxV, hV⟩
  obtain ⟨U', hTU', hU'le, hU'⟩ := exists_affine_principal_of_locallyPrincipal_list _ hL ⟨U, hU⟩ T hT hTU
  exact ⟨U'.1, U'.2, hTU', hU'le, hU'⟩

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem resolvedLocalRingsSmoothStableCover_of_generatorsSnc (h4 : GeneratorsSncOnChart.{u}) : ResolvedLocalRingsSmoothStableCover.{u} :=
  resolvedLocalRingsSmoothStableCover_of_principal_snc principalAffineNeighbourhoodExists h4

end Foliation.AllRanks.Global.Assembly
