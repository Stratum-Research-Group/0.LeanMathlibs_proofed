import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocalHomogeneousProductComp
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GenericFibersComp
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']

theorem isLocalHomogeneousProductAt_of_isLocallyProductAffine {j j' : ℕ} {G : TorusGrading Λ K j} {G' : TorusGrading Λ K' j'} {X : PointSpace Λ K} {X' : PointSpace Λ K'}
    (hL : IsLocallyProductAffineTorusGraded G G' X X') {R' : Subalgebra Λ K'} (hR' : R' ∈ X') :
    IsLocalHomogeneousProductAt G G' (IsScalarTower.toAlgHom Λ K K') X X' R' := by
  obtain ⟨Ach, e₁, e₂, z, hAch, hInv, hAX, hind, hz, hR'B, hBeq⟩ := hL R' hR'
  have heq : mixedLaurentExtensionAway (IsScalarTower.toAlgHom Λ K K') Ach z 1 = Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪
      Set.range z ∪ {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹}) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin hx) ?_)
      intro x hx
      rw [Set.mem_singleton_iff.1 hx, inv_one]
      exact Subalgebra.one_mem _
    · exact Algebra.adjoin_mono (fun x hx => Or.inl hx)
  refine ⟨Ach, e₁, e₂, z, 1, hAch, hInv, hAX, ?_, hz, Subalgebra.one_mem _, one_ne_zero, ⟨0, G'.one⟩, ?_, ?_⟩
  · intro P hP
    exact (algebraicIndependent_iff.1 hind) P (by rw [MvPolynomial.aeval_def]; exact hP)
  · rw [heq]
    exact hR'B
  · rw [heq, hBeq]
    exact fun R hR => hR.1
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
