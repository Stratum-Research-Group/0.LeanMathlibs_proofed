import Foliation.Curves.GaloisCharts.ChartMembersOverLcLocus

namespace Foliation.Curves.GaloisCharts

universe u

theorem descendedResolutionIsoOverLcLocus : DescendedResolutionIsoOverLcLocus.{u} := by
  intro R hR k K L _ _ _ _ _ _ _ _ D hD sX AX sW AW m hW hXs A G l hA g ζ hch hDt
  refine ⟨fun OX hOX hlc hOA => exists_resolutionMember_comap_eq_of_lcLocus hD hW hXs hA hch hR hDt hOX hlc hOA, ?_⟩
  intro O hO OX hOX hlc hdom
  obtain ⟨_, _, _, h⟩ := resolutionMember_eq_localization_of_dominates_lcLocus hD hW hXs hA hch hR hDt hO hOX hlc hdom
  exact h

end Foliation.Curves.GaloisCharts
