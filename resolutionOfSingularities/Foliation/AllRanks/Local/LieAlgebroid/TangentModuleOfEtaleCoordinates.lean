import Foliation.AllRanks.Local.LieAlgebroid.TangentModuleHomogeneousBasis
import Foliation.AllRanks.Local.Assembly.DerivedFactsOsharp

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid

theorem isHomogeneousParameterCompletion_of_derivedCompletion {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [Field E] [Algebra k E] {D : UniformizationData k Ω E} (hd : D.BoundaryNormalizationIsRegular) :
    ∃ (nb : Fin D.numBoundary → D.boundaryNormalization), (∀ i, (nb i : E) = D.n i) ∧ IsFreeStronglyGoodAt D.K D.F D.boundaryNormalization nb ∧
      ∃ (e' : ℕ) (nl : Fin e' → E) (bl : Fin e' → Fin D.numBoundary → ℤ), IsHomogeneousParameterCompletion D nl bl := by
  obtain ⟨hreg, nb, hnb, -, hGG, e, nl0, hhom, hspan, hdim⟩ := hd
  choose k0 hk0 bl hbl using hhom
  refine ⟨nb, hnb, hGG, e, fun l => (nl0 l : E), bl, ⟨fun l => ⟨k0 l, hk0 l, hbl l⟩, fun l => ?_,
    ⟨hreg, nb, nl0, hnb, fun l => rfl, hspan, hdim⟩⟩⟩
  have hm : nl0 l ∈ maximalIdeal D.boundaryNormalization := by
    rw [← hspan]; exact Ideal.subset_span (Or.inr ⟨l, rfl⟩)
  exact (isInMaximalIdeal_iff (nl0 l).2).2 hm

theorem tangentModuleGradedFree_of_etaleCoordinates (hE : EtaleCoordinatesExist.{u}) : TangentModuleGradedFree.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D hC
  have hv := hC.toIsValidWithoutGoodOrDensity
  obtain ⟨nb, hnb, hGG, e, nl, bl, hP⟩ := isHomogeneousParameterCompletion_of_derivedCompletion (Assembly.boundaryNormalizationIsRegularOfValid_holds k Ω E D n ρ hC)
  obtain ⟨np, cp, hEC⟩ := hE k Ω E n ρ D hC e nl bl hP
  obtain ⟨τ, dn, dl, hF⟩ := exists_isLogFrame hv hP hEC
  exact ⟨fun X Y hX hY => Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_lie hv hX hY, exists_isHomogeneousBasis_of_frame_of_isFreeStronglyGoodAt hv hF hnb hGG, ⟨nb, hnb, hGG⟩,
    fun X al hB Y g hY hI χ => exists_gradedPart_isInIsotropyIdeal hv X al hB Y g hY hI χ, np, cp, τ, e, nl, bl, dn, dl, hF⟩

end Foliation.AllRanks.Local.LieAlgebroid
