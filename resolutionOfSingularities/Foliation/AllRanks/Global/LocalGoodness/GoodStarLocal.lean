import Foliation.AllRanks.Global.LocalGoodness.LogTangentBasicOpens
import Foliation.AllRanks.Global.LocalGoodness.ChangeOfTrivialization
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealSumsProducts
import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

attribute [local instance] algebraAway

set_option synthInstance.maxHeartbeats 200000

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem admissibleCover_properties (hS : FoliationSetting K F X π) {V : Model k K} (N : EtaleNeighborhood K V) {C' : Subalgebra k E}
    (hadm : IsAdmissibleCover N.etaleRing C' (piGens K X π N.piece)) :
    CharZero k ∧ Algebra.IsAlgebraic K E ∧ C'.FG ∧ N.etaleRing ≤ C' ∧ K ≤ fractionFieldIn C' ∧
      piGens K X π N.piece ⊆ N.etaleRing := by
  have : CharZero k := hS.2.1
  have hle : N.etaleRing ≤ C' := le_admissibleCover hadm
  exact ⟨this, hS.2.2.2.1, (admissibleCover_fg_integrallyClosed (etaleNeighborhood_fg N) hadm).1, hle,
    FieldCriterion.le_fracE_of_isChart K N.isChart_piece (N.piece_le_etaleRing.trans hle), sectionsOnPiece_subset_etaleRing N _⟩

theorem goodStar_away (hS : FoliationSetting K F X π) {V : Model k K} (N : EtaleNeighborhood K V) {C' : Subalgebra k E}
    (hadm : IsAdmissibleCover N.etaleRing C' (piGens K X π N.piece)) (hG : IsFoliationGoodProjective K F C' (piGens K X π N.piece))
    (g : N.etaleRing) (hg0 : g ≠ 0) : IsFoliationGoodProjective K F (awayIn C' (g : E)) (piGens K X π N.piece) := by
  obtain ⟨hc, hK, hfg, hle, hKC, hPA⟩ := admissibleCover_properties hS N hadm
  have hg : (g : E) ∈ C' := hle g.2
  have hg0' : (g : E) ≠ 0 := fun h => hg0 (Subtype.ext h)
  have hPC : piGens K X π N.piece ⊆ C' := hPA.trans hle
  exact ⟨tsharp_away_projective K hK F C' hfg hKC hg hg0' hPC hG.1,
    tsharp_away_finite K hK F C' hfg hKC hg hg0' hPC hG.2.1, latticesInValuationSpans_away K F C' hg hg0' hPC hG.2.2⟩

def valuationCentreIdeal {A C : Subalgebra k E} (hAC : A ≤ C) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ))
    (hC : ∀ x ∈ C, x ∈ valuationRingIn (fractionFieldIn C) μ) : Ideal A :=
  (valuationCenterIdeal C (fractionFieldIn C) μ hC).comap (Subalgebra.inclusion hAC)

theorem valuationCentreIdeal_isPrime {A C : Subalgebra k E} (hAC : A ≤ C) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ))
    (hC : ∀ x ∈ C, x ∈ valuationRingIn (fractionFieldIn C) μ) : (valuationCentreIdeal hAC μ hC).IsPrime :=
  haveI := valuationCenterIdeal_isPrime C (fractionFieldIn C) μ hC
  Ideal.comap_isPrime _ _

theorem valuation_eq_zero_of_not_mem_valuationCentreIdeal {A C : Subalgebra k E} (hAC : A ≤ C) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ))
    (hC : ∀ x ∈ C, x ∈ valuationRingIn (fractionFieldIn C) μ) {g : A} (hg : g ∉ valuationCentreIdeal hAC μ hC) :
    ∃ hgF : (g : E) ∈ fractionFieldIn C, μ ⟨g, hgF⟩ = 0 := by
  obtain ⟨hgF, hμg⟩ := hC g (hAC g.2)
  refine ⟨hgF, le_antisymm ?_ hμg⟩
  by_contra hlt
  exact hg ⟨hgF, lt_of_not_ge hlt⟩

theorem goodStar_of_local (hS : FoliationSetting K F X π) {V : Model k K} (N : EtaleNeighborhood K V) {C' : Subalgebra k E}
    (hadm : IsAdmissibleCover N.etaleRing C' (piGens K X π N.piece))
    (H : ∀ P : Ideal N.etaleRing, P.IsPrime → ∃ g : N.etaleRing, g ∉ P ∧
      IsFoliationGoodProjective K F (awayIn C' (g : E)) (piGens K X π N.piece)) :
    IsFoliationGoodProjective K F C' (piGens K X π N.piece) := by
  obtain ⟨hc, hK, hfg, hle, hKC, hPA⟩ := admissibleCover_properties hS N hadm
  have hPC : piGens K X π N.piece ⊆ C' := hPA.trans hle
  classical

  let Sg : Set C' := {c | ∃ g : N.etaleRing, (g : E) = (c : E) ∧ g ≠ 0 ∧
    IsFoliationGoodProjective K F (awayIn C' (g : E)) (piGens K X π N.piece)}
  have hspan : Ideal.span Sg = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hSM⟩ := Ideal.exists_le_maximal _ hne
    have hQ : (M.comap (Subalgebra.inclusion hle)).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨g, hgQ, hgG⟩ := H _ hQ
    have hg0 : g ≠ 0 := fun h => hgQ (by rw [h]; exact Ideal.zero_mem _)
    exact hgQ (Ideal.mem_comap.2 (hSM (Ideal.subset_span ⟨g, rfl, hg0, hgG⟩)))
  obtain ⟨t, htS, ht⟩ := (Ideal.span_eq_top_iff_finite Sg).1 hspan
  have ht0 : ∀ r ∈ t, (r : E) ≠ 0 := by
    intro r hr
    obtain ⟨g, hgr, hg0, -⟩ := htS hr
    rw [← hgr]; exact fun h => hg0 (Subtype.ext h)
  have hPF := tsharp_projective_finite_of_cover K hK F C' hfg hKC hPC t ht ht0 (by
    intro r hr
    obtain ⟨g, hgr, -, hgG⟩ := htS hr
    rw [← hgr]; exact ⟨hgG.1, hgG.2.1⟩)
  refine ⟨hPF.1, hPF.2, ?_⟩
  apply latticesInValuationSpans_of_local K F C' hfg hPC
  intro μ hμ
  obtain ⟨g, hgQ, hgG⟩ := H _ (valuationCentreIdeal_isPrime hle μ hμ.2.1)
  have hg0 : g ≠ 0 := fun h => hgQ (by rw [h]; exact Ideal.zero_mem _)
  exact ⟨g, hle g.2, fun h => hg0 (Subtype.ext h), valuation_eq_zero_of_not_mem_valuationCentreIdeal hle μ hμ.2.1 hgQ, hgG.2.2⟩

end Foliation.AllRanks.Global.LocalGoodness
