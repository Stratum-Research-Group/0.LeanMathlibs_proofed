import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicLatticeCriterion

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

theorem preGood_iUnion : PreGoodUnion := by
  intro k E _ _ _ _ _ _ K _ F W πW ι Vs _ hV R hR
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hR
  obtain ⟨N, hN, A', hA'⟩ := hV i R hi
  let N' : EtaleNeighborhood K (⋃ i, Vs i) :=
    { piece := N.piece
      etaleRing := N.etaleRing
      isChart_piece := N.isChart_piece
      spec_piece_subset := N.spec_piece_subset.trans (Set.subset_iUnion Vs i)
      piece_le_etaleRing := N.piece_le_etaleRing
      etale := N.etale
      isIntegrallyClosed := N.isIntegrallyClosed }
  exact ⟨N', hN, A', hA'⟩

theorem lmu_eq_dlog_mem (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (K' : IntermediateField k E)
    (μ : AddValuation K' (WithTop ℤ)) (hdiv : Statement.CompleteModels.IsDivisorial k μ) :
    foliationValuationLattice K F K' μ = {θ | θ ∈ extendedFoliation K F ∧ θ ∈ derivationsPreserving K' ∧ ∀ f ∈ K', f ≠ 0 → θ f / f ∈ valuationRingIn K' μ} := by
  ext θ
  constructor
  · rintro ⟨hF, hL⟩
    exact ⟨hF, hL.1, (mem_valuationLogDerivations_iff_dlog k E K' μ hdiv θ hL.1).1 hL⟩
  · rintro ⟨hF, hD, hf⟩
    exact ⟨hF, (mem_valuationLogDerivations_iff_dlog k E K' μ hdiv θ hD).2 hf⟩

theorem lmuDualDescription_of_dualBasisCriterion (hc : LatticeInSpanIffDualInLogForms.{u}) : LatticeDualInLogForms.{u} := by
  intro k E _ _ _ _ _ _ K hK F K' hKK' μ hdiv
  refine ⟨lmu_eq_dlog_mem k E K F K' μ hdiv, ?_⟩
  intro δ hδ hind hspan j
  exact (hc k E K hK F K' hKK' μ hdiv δ (fun i => ⟨(hδ i).1, (hδ i).2.1⟩) hind).1 hspan j

theorem goodCover_normalization_of_etale_of_etaleStable (hd : EtaleBaseChangeGoodCoverStable.{u}) : GoodCoverOfEtale.{u} := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hFG hKA hP hne hgood A' het hint
  have hc : ∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A P := fun f hf =>
    ⟨1, by
      rw [pow_one]
      exact Submodule.subset_span hf⟩
  exact (hd k E K hK F A A₁ P hFG hKA hP hne hgood P hP hc A' het hint).2.1

end Foliation.AllRanks.Global.InvariantIdeals
