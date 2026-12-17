import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TorusGaussValue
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

open scoped NNReal

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.productPiece (s t : Finset (Fin jj → ℤ)) (c d : (Fin jj → ℤ) → K) (l : Fin jj → ℤ) : K :=
  ∑ q ∈ (s ×ˢ t).filter (fun q => q.1 + q.2 = l), c q.1 * d q.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isHomogeneousDecomposition_mul (G : TorusGrading k K jj) {x y : K} {s t : Finset (Fin jj → ℤ)} {c d : (Fin jj → ℤ) → K}
    (hx : IsHomogeneousDecomposition G x s c) (hy : IsHomogeneousDecomposition G y t d) :
    IsHomogeneousDecomposition G (x * y) ((s ×ˢ t).image (fun q => q.1 + q.2)) (productPiece s t c d) := by
  classical
  refine ⟨fun l => Submodule.sum_mem _ fun q hq => ?_, ?_⟩
  · have hq' := (Finset.mem_filter.1 hq).2
    rw [← hq']
    exact G.mul _ _ _ _ (hx.1 q.1) (hy.1 q.2)
  · rw [hx.2, hy.2, Finset.sum_mul_sum, ← Finset.sum_product']
    unfold productPiece
    exact (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_mul_le (G : TorusGrading k K jj) (w : LocalSeminorm k K) {x y : K} {s t : Finset (Fin jj → ℤ)}
    {c d : (Fin jj → ℤ) → K} (hx : IsHomogeneousDecomposition G x s c) (hy : IsHomogeneousDecomposition G y t d) (hcR : ∀ l, c l ∈ w.R)
    (hdR : ∀ l, d l ∈ w.R) : torusGaussValue G w (x * y) ≤ torusGaussValue G w x * torusGaussValue G w y := by
  classical
  rw [torusGaussValue_eq_sup G w (isHomogeneousDecomposition_mul G hx hy), torusGaussValue_eq_sup G w hx, torusGaussValue_eq_sup G w hy]
  refine Finset.sup_le fun l _ => ?_
  refine (nnValue_sum_le w _ _ fun q _ => w.R.mul_mem (hcR q.1) (hdR q.2)).trans (Finset.sup_le fun q hq => ?_)
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
  rw [nnValue_mul w (hcR q.1) (hdR q.2)]
  exact mul_le_mul' (Finset.le_sup (f := fun l => nnValue w (c l)) hq1) (Finset.le_sup (f := fun l => nnValue w (d l)) hq2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_lex_min_nnValue_eq_sup (w : LocalSeminorm k K) (s : Finset (Fin jj → ℤ)) (c : (Fin jj → ℤ) → K)
    (hpos : 0 < s.sup (fun l => nnValue w (c l))) :
    ∃ a0 ∈ s, nnValue w (c a0) = s.sup (fun l => nnValue w (c l)) ∧
      ∀ a ∈ s, toLex a < toLex a0 → nnValue w (c a) < s.sup (fun l => nnValue w (c l)) := by
  classical
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp at hpos
  obtain ⟨a1, ha1, he1⟩ := Finset.exists_mem_eq_sup s hne (fun l => nnValue w (c l))
  set s1 := s.filter (fun a => nnValue w (c a) = s.sup (fun l => nnValue w (c l))) with hs1
  have hne1 : s1.Nonempty := ⟨a1, Finset.mem_filter.2 ⟨ha1, he1.symm⟩⟩
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image s1 toLex hne1
  obtain ⟨ha0s, ha0e⟩ := Finset.mem_filter.1 ha0
  refine ⟨a0, ha0s, ha0e, fun a ha hlt => lt_of_le_of_ne (Finset.le_sup (f := fun l => nnValue w (c l)) ha) ?_⟩
  intro heq
  exact absurd (hmin a (Finset.mem_filter.2 ⟨ha, heq⟩)) (not_le.2 hlt)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_mul (G : TorusGrading k K jj) (w : LocalSeminorm k K) {x y : K} {s t : Finset (Fin jj → ℤ)}
    {c d : (Fin jj → ℤ) → K} (hx : IsHomogeneousDecomposition G x s c) (hy : IsHomogeneousDecomposition G y t d) (hcR : ∀ l, c l ∈ w.R)
    (hdR : ∀ l, d l ∈ w.R) : torusGaussValue G w (x * y) = torusGaussValue G w x * torusGaussValue G w y := by
  classical
  refine le_antisymm (torusGaussValue_mul_le G w hx hy hcR hdR) ?_
  rw [torusGaussValue_eq_sup G w (isHomogeneousDecomposition_mul G hx hy), torusGaussValue_eq_sup G w hx, torusGaussValue_eq_sup G w hy]
  set gx := s.sup (fun l => nnValue w (c l)) with hgx
  set gy := t.sup (fun l => nnValue w (d l)) with hgy
  rcases (zero_le : (0:ℝ≥0) ≤ gx).eq_or_lt with h0 | hpx
  · rw [← h0, zero_mul]; exact bot_le
  rcases (zero_le : (0:ℝ≥0) ≤ gy).eq_or_lt with h0 | hpy
  · rw [← h0, mul_zero]; exact bot_le
  obtain ⟨a0, ha0, ha0e, ha0m⟩ := exists_lex_min_nnValue_eq_sup w s c hpx
  obtain ⟨b0, hb0, hb0e, hb0m⟩ := exists_lex_min_nnValue_eq_sup w t d hpy
  have hq0 : (a0, b0) ∈ (s ×ˢ t).filter (fun q => q.1 + q.2 = a0 + b0) :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha0, hb0⟩, rfl⟩
  have hl0 : a0 + b0 ∈ (s ×ˢ t).image (fun q => q.1 + q.2) :=
    Finset.mem_image.2 ⟨(a0, b0), Finset.mem_product.2 ⟨ha0, hb0⟩, rfl⟩
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun l => nnValue w (productPiece s t c d l)) hl0)
  have hValueMulEq : nnValue w (c a0 * d b0) = gx * gy := by rw [nnValue_mul w (hcR a0) (hdR b0), ha0e, hb0e]
  have hrest : nnValue w (∑ q ∈ ((s ×ˢ t).filter (fun q => q.1 + q.2 = a0 + b0)).erase (a0, b0), c q.1 * d q.2)
      < gx * gy := by
    refine lt_of_le_of_lt (nnValue_sum_le w _ _ fun q _ => w.R.mul_mem (hcR q.1) (hdR q.2)) ?_
    rw [Finset.sup_lt_iff (mul_pos hpx hpy)]
    intro q hq
    obtain ⟨hqne, hqF⟩ := Finset.mem_erase.1 hq
    obtain ⟨hqst, hqsum⟩ := Finset.mem_filter.1 hqF
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hqst
    rw [nnValue_mul w (hcR q.1) (hdR q.2)]
    have hc1 : nnValue w (c q.1) ≤ gx := Finset.le_sup (f := fun l => nnValue w (c l)) hq1
    have hd2 : nnValue w (d q.2) ≤ gy := Finset.le_sup (f := fun l => nnValue w (d l)) hq2
    rcases lt_trichotomy (toLex q.1) (toLex a0) with hlt | heq | hgt
    · calc nnValue w (c q.1) * nnValue w (d q.2) ≤ nnValue w (c q.1) * gy := mul_le_mul' le_rfl hd2
        _ < gx * gy := mul_lt_mul_of_pos_right (ha0m q.1 hq1 hlt) hpy
    · have e1 : q.1 = a0 := toLex.injective heq
      have e2 : q.2 = b0 := by
        have := hqsum; rw [e1] at this; exact add_left_cancel this
      exact absurd (Prod.ext e1 e2) hqne
    · have hlt2 : toLex q.2 < toLex b0 := by
        by_contra hn
        have h3 : toLex a0 + toLex b0 < toLex q.1 + toLex q.2 := add_lt_add_of_lt_of_le hgt (not_lt.1 hn)
        have h4 : toLex (a0 + b0) = toLex (q.1 + q.2) := by rw [hqsum]
        rw [toLex_add, toLex_add] at h4
        exact absurd h4 (ne_of_lt h3)
      calc nnValue w (c q.1) * nnValue w (d q.2) ≤ gx * nnValue w (d q.2) := mul_le_mul' hc1 le_rfl
        _ < gx * gy := mul_lt_mul_of_pos_left (hb0m q.2 hq2 hlt2) hpx
  unfold productPiece
  rw [← Finset.add_sum_erase _ _ hq0]
  rw [nnValue_add_eq_of_lt w (w.R.mul_mem (hcR a0) (hdR b0))
    (Subalgebra.sum_mem _ fun q _ => w.R.mul_mem (hcR q.1) (hdR q.2)) (by rw [hValueMulEq]; exact hrest)]
  exact hValueMulEq.symm

end TorusGaussPoint

end TorusGaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
