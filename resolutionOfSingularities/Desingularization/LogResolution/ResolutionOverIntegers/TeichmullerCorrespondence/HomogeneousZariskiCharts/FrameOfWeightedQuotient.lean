import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.WeightedQuotientGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.EtaleChartsNearBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
universe u

theorem existsFrameOfWeightedQuotient_of_isNoetherianRing (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : ExistsFrameOfWeightedQuotient Λ := by
  intro ι _ n w I g d p hI hinj hG hp hpu hpg hg hsnc hS2
  have : I.IsPrime := hI
  have h : IsWeakGrading (weightedQuotientPiece (Λ := Λ) w I) :=
    ⟨one_mem_weightedQuotientPiece w I, fun ha hb => mul_mem_weightedQuotientPiece w I ha hb, mem_iSup_weightedQuotientPiece w I, eq_zero_of_sum_weightedQuotientPiece_eq_zero w I hG⟩
  have hpg' : ((p : ℕ) : MvPolynomial ι Λ ⧸ I) ∈ Ideal.span {Ideal.Quotient.mk I g} := by
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hpg
    rwa [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_span, Set.image_singleton,
      map_natCast] at h1
  have hS2' : ∀ Q : Ideal (MvPolynomial ι Λ ⧸ I), Q.IsPrime → ∃ (s t : MvPolynomial ι Λ ⧸ I) (e : Fin n → ℤ),
      s ∉ Q ∧ t ∉ Q ∧ s ∈ weightedQuotientPiece w I e ∧ t ∈ weightedQuotientPiece w I (e - d) := by
    intro Q hQ
    obtain ⟨s, t, e, hs, ht, hse, hte⟩ := hS2 (Q.comap (Ideal.Quotient.mk I)) (Ideal.comap_isPrime _ _)
      (fun x hx => by rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Q.zero_mem)
    exact ⟨_, _, e, hs, ht, mk_mem_weightedQuotientPiece w I hse, mk_mem_weightedQuotientPiece w I hte⟩
  obtain ⟨hfs, F, hAA, hX, hpF, hFrameEq, hSnc, hPull⟩ :=
    exists_equivariantBoundaryVariety hinj h (Ideal.Quotient.mk I g) d p hp hpu hpg' (mk_mem_weightedQuotientPiece w I hg) hsnc hS2'
  refine ⟨FractionRing (MvPolynomial ι Λ ⧸ I), inferInstance, inferInstance, hfs, F, fractionChart Λ _, equivFractionChart Λ _, hAA, hX,
    hpF, hSnc, fun R hR => hPull R hR, fun l x hx => ?_⟩
  rw [hFrameEq]
  exact algebraMap_mem_fractionGrading_piece h (mk_mem_weightedQuotientPiece w I hx)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
