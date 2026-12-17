import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TorusGaussValueMultiplicative
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussPoint

namespace TorusGaussPoint

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toGrading {k K : Type u} [Field k] [Field K] [Algebra k K] (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K jj) : TorusGrading k K jj :=
  ⟨G.pc, G.one, G.mul, G.inv, G.indep, G.frac⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_isHomogeneousDecomposition_of_mem_iSup (G : TorusGrading k K jj) {x : K} (hx : x ∈ ⨆ l, G.pc l) : ∃ s c, IsHomogeneousDecomposition G x s c := by
  classical
  refine Submodule.iSup_induction G.pc (motive := fun x => ∃ s c, IsHomogeneousDecomposition G x s c) hx ?_ ?_ ?_
  · intro l y hy
    refine ⟨{l}, fun l' => if l' = l then y else 0, fun l' => ?_, by simp⟩
    show (if l' = l then y else 0) ∈ G.pc l'
    split_ifs with h
    · subst h
      exact hy
    · exact zero_mem _
  · exact ⟨∅, fun _ => 0, fun _ => zero_mem _, by simp⟩
  · rintro y z ⟨s, c, hc⟩ ⟨t, d, hd⟩
    refine ⟨s ∪ t, fun l => (if l ∈ s then c l else 0) + (if l ∈ t then d l else 0),
      fun l => add_mem (ite_mem_piece G hc.1 l) (ite_mem_piece G hd.1 l), ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right, ← hc.2, ← hd.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.mem_iSup_of_isHomogeneousDecomposition (G : TorusGrading k K jj) {x : K} {s c} (h : IsHomogeneousDecomposition G x s c) : x ∈ ⨆ l, G.pc l := by
  rw [h.2]
  exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l (h.1 l)

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isHomogeneousDecomposition_filter_ne_zero (G : TorusGrading k K jj) {x : K} {s c} (h : IsHomogeneousDecomposition G x s c) :
    IsHomogeneousDecomposition G x (s.filter (fun l => c l ≠ 0)) c ∧ ∀ l ∈ s.filter (fun l => c l ≠ 0), c l ≠ 0 := by
  classical
  refine ⟨⟨h.1, ?_⟩, fun l hl => (Finset.mem_filter.1 hl).2⟩
  rw [h.2, Finset.sum_filter_ne_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.productPiece_add_eq_mul_of_lex_min (s t : Finset (Fin jj → ℤ)) (c d : (Fin jj → ℤ) → K) {a0 b0 : Fin jj → ℤ} (ha0 : a0 ∈ s)
    (hb0 : b0 ∈ t) (hamin : ∀ a ∈ s, toLex a0 ≤ toLex a) (hbmin : ∀ b ∈ t, toLex b0 ≤ toLex b) :
    productPiece s t c d (a0 + b0) = c a0 * d b0 := by
  unfold productPiece
  rw [Finset.sum_eq_single (a0, b0)]
  · intro q hq hne
    exfalso
    obtain ⟨hqst, hqsum⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hqst
    rcases (hamin q.1 hq1).lt_or_eq with hlt | heq
    · have h3 : toLex a0 + toLex b0 < toLex q.1 + toLex q.2 := add_lt_add_of_lt_of_le hlt (hbmin q.2 hq2)
      have h4 : toLex (q.1 + q.2) = toLex (a0 + b0) := by rw [hqsum]
      rw [toLex_add, toLex_add] at h4
      exact absurd h4 (ne_of_gt h3)
    · have e1 : q.1 = a0 := (toLex.injective heq).symm
      have e2 : q.2 = b0 := by
        have h5 := hqsum
        rw [e1] at h5
        exact add_left_cancel h5
      exact hne (Prod.ext e1 e2)
  · intro hn
    exact (hn (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha0, hb0⟩, rfl⟩)).elim

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.productPiece_add_eq_mul_of_lex_max (s t : Finset (Fin jj → ℤ)) (c d : (Fin jj → ℤ) → K) {a0 b0 : Fin jj → ℤ} (ha0 : a0 ∈ s)
    (hb0 : b0 ∈ t) (hamax : ∀ a ∈ s, toLex a ≤ toLex a0) (hbmax : ∀ b ∈ t, toLex b ≤ toLex b0) :
    productPiece s t c d (a0 + b0) = c a0 * d b0 := by
  unfold productPiece
  rw [Finset.sum_eq_single (a0, b0)]
  · intro q hq hne
    exfalso
    obtain ⟨hqst, hqsum⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hqst
    rcases (hamax q.1 hq1).lt_or_eq with hlt | heq
    · have h3 : toLex q.1 + toLex q.2 < toLex a0 + toLex b0 := add_lt_add_of_lt_of_le hlt (hbmax q.2 hq2)
      have h4 : toLex (q.1 + q.2) = toLex (a0 + b0) := by rw [hqsum]
      rw [toLex_add, toLex_add] at h4
      exact absurd h4 (ne_of_lt h3)
    · have e1 : q.1 = a0 := toLex.injective heq
      have e2 : q.2 = b0 := by
        have h5 := hqsum
        rw [e1] at h5
        exact add_left_cancel h5
      exact hne (Prod.ext e1 e2)
  · intro hn
    exact (hn (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha0, hb0⟩, rfl⟩)).elim

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.add_eq_zero_of_mul_eq_one_of_productPiece_eq (G : TorusGrading k K jj) {x y : K} {s t c d} (hx : IsHomogeneousDecomposition G x s c) (hy : IsHomogeneousDecomposition G y t d)
    (hxy : x * y = 1) {a0 b0 : Fin jj → ℤ} (ha0 : a0 ∈ s) (hb0 : b0 ∈ t)
    (hpe : productPiece s t c d (a0 + b0) = c a0 * d b0) (hc : c a0 ≠ 0) (hd : d b0 ≠ 0) : a0 + b0 = 0 := by
  have h1 : IsHomogeneousDecomposition G (x * y) {0} (fun l => if l = 0 then 1 else 0) := by
    rw [hxy]
    exact isHomogeneousDecomposition_single G G.one
  have hu := isHomogeneousDecomposition_unique G (isHomogeneousDecomposition_mul G hx hy) h1 (a0 + b0)
  rw [if_pos (Finset.mem_image.2 ⟨(a0, b0), Finset.mem_product.2 ⟨ha0, hb0⟩, rfl⟩), hpe] at hu
  by_contra hne
  rw [if_neg (by simpa using hne)] at hu
  exact mul_ne_zero hc hd hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_mem_piece_of_mul_eq_one (G : TorusGrading k K jj) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l)
    (hxy : x * y = 1) : ∃ m, x ∈ G.pc m := by
  classical
  obtain ⟨s0, c, hc0⟩ := exists_isHomogeneousDecomposition_of_mem_iSup G hx
  obtain ⟨t0, d, hd0⟩ := exists_isHomogeneousDecomposition_of_mem_iSup G hy
  obtain ⟨hc, hcnz⟩ := isHomogeneousDecomposition_filter_ne_zero G hc0
  obtain ⟨hd, hdnz⟩ := isHomogeneousDecomposition_filter_ne_zero G hd0
  set s := s0.filter (fun l => c l ≠ 0)
  set t := t0.filter (fun l => d l ≠ 0)
  have hx0 : x ≠ 0 := fun h => by
    rw [h, zero_mul] at hxy
    exact zero_ne_one hxy
  have hy0 : y ≠ 0 := fun h => by
    rw [h, mul_zero] at hxy
    exact zero_ne_one hxy
  have hsne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx0
    rw [hc.2, h, Finset.sum_empty]
  have htne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hy0
    rw [hd.2, h, Finset.sum_empty]
  obtain ⟨amin, hamin, hamin'⟩ := Finset.exists_min_image s toLex hsne
  obtain ⟨amax, hamax, hamax'⟩ := Finset.exists_max_image s toLex hsne
  obtain ⟨bmin, hbmin, hbmin'⟩ := Finset.exists_min_image t toLex htne
  obtain ⟨bmax, hbmax, hbmax'⟩ := Finset.exists_max_image t toLex htne
  have e1 := add_eq_zero_of_mul_eq_one_of_productPiece_eq G hc hd hxy hamin hbmin (productPiece_add_eq_mul_of_lex_min s t c d hamin hbmin hamin' hbmin')
    (hcnz _ hamin) (hdnz _ hbmin)
  have e2 := add_eq_zero_of_mul_eq_one_of_productPiece_eq G hc hd hxy hamax hbmax (productPiece_add_eq_mul_of_lex_max s t c d hamax hbmax hamax' hbmax')
    (hcnz _ hamax) (hdnz _ hbmax)
  have heq : amin = amax := by
    rcases (hamin' amax hamax).lt_or_eq with hlt | h
    · exfalso
      have h3 : toLex amin + toLex bmin < toLex amax + toLex bmax :=
        add_lt_add_of_lt_of_le hlt (hbmin' bmax hbmax)
      have h4 : toLex (amin + bmin) = toLex (amax + bmax) := by rw [e1, e2]
      rw [toLex_add, toLex_add] at h4
      exact absurd h4 (ne_of_lt h3)
    · exact toLex.injective h
  have hs1 : s = {amin} := by
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha
      exact toLex.injective (le_antisymm (by rw [heq]; exact hamax' a ha) (hamin' a ha))
    · rintro rfl
      exact hamin
  refine ⟨amin, ?_⟩
  rw [hc.2, hs1, Finset.sum_singleton]
  exact hc.1 amin

end TorusGaussPoint

end TorusGaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
