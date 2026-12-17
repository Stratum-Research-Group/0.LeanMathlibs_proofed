import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TorusGaussPointConstruction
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
variable {G : TorusGrading k K jj} {w : LocalSeminorm k K} {A : Subalgebra k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_homogeneous_denominator_of_mem_localizationAt (H : GaussPointData G w A) (P : Ideal A) (hP : P.IsPrime) {g : K} {m : Fin jj → ℤ} (hg : g ∈ G.pc m)
    (hgP : g ∈ localizationAt A P) : ∃ (a s : A) (l0 : Fin jj → ℤ), (s : K) ∈ G.pc l0 ∧ s ∉ P ∧ g * (s : K) = a := by
  classical
  obtain ⟨a, s, hs, e⟩ := exists_mul_eq_of_mem_localizationAt A P hP hgP
  obtain ⟨t, d, hd, hdA⟩ := H.dec s s.2
  obtain ⟨ta, c, hc, hcA⟩ := H.dec a a.2
  have hex : ∃ l0 ∈ t, (⟨d l0, hdA l0⟩ : A) ∉ P := by
    by_contra hn
    push Not at hn
    apply hs
    have : s = ∑ l ∈ t, (⟨d l, hdA l⟩ : A) := Subtype.ext (by rw [hd.2]; push_cast; rfl)
    rw [this]
    exact Ideal.sum_mem _ hn
  obtain ⟨l0, hl0, hl0P⟩ := hex
  have hD : IsHomogeneousDecomposition G (a : K) (t.image (fun l => m + l)) (fun l' => g * d (l' - m)) := by
    refine ⟨fun l' => ?_, ?_⟩
    · have := G.mul _ _ _ _ hg (hd.1 (l' - m))
      rwa [add_sub_cancel] at this
    · rw [← e, hd.2, Finset.mul_sum, Finset.sum_image (fun x _ y _ h => add_left_cancel h)]
      simp
  have hu := isHomogeneousDecomposition_unique G hc hD (m + l0)
  rw [if_pos (Finset.mem_image_of_mem _ hl0), add_sub_cancel_left] at hu
  have hmem : g * d l0 ∈ A := by
    rw [← hu]; split_ifs
    · exact hcA _
    · exact A.zero_mem
  exact ⟨⟨_, hmem⟩, ⟨d l0, hdA l0⟩, l0, hd.1 l0, hl0P, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_ne_zero_iff_isUnitIn (H : GaussPointData G w A) {s : K} {l : Fin jj → ℤ} (hs : s ∈ G.pc l) (hsA : s ∈ A) :
    torusGaussValue G w s ≠ 0 ↔ IsUnitIn w.R s := by
  rw [torusGaussValue_of_mem_piece G w hs, ne_eq, ← NNReal.coe_eq_zero, coe_nnValue, w.supp s (H.sub s hsA), not_not]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussPoint_agree_of_mem_piece (H : GaussPointData G w A) (q : Ideal A) (hq : q.IsPrime) (hwR : w.R = localizationAt A q)
    (hq' : ∀ a : A, a ∈ q ↔ ¬ IsUnitIn w.R a) {g : K} {m : Fin jj → ℤ} (hg : g ∈ G.pc m) :
    (g ∈ w.R ↔ g ∈ (torusGaussPoint H).R) ∧ (torusGaussPoint H).v g = w.v g := by
  have fwd : g ∈ w.R → g ∈ (torusGaussPoint H).R ∧ (torusGaussPoint H).v g = w.v g := by
    intro hgw
    rw [hwR] at hgw
    obtain ⟨a, s, l0, hsl, hsq, e⟩ := exists_homogeneous_denominator_of_mem_localizationAt H q hq hg hgw
    have hsU : IsUnitIn w.R s := by by_contra h; exact hsq ((hq' s).2 h)
    have hsg : s ∉ gaussKernel H := fun h => ((torusGaussValue_ne_zero_iff_isUnitIn H hsl s.2).2 hsU) h
    have hr : IsFractionRep H g a s := ⟨hsg, e⟩
    refine ⟨mem_localizationAt_of_isFractionRep H hr, ?_⟩
    show gaussValue H g = w.v g
    have ha : (a : K) ∈ G.pc (m + l0) := by rw [← e]; exact G.mul _ _ _ _ hg hsl
    rw [gaussValue_eq_div H hr, torusGaussValue_of_mem_piece G w ha, torusGaussValue_of_mem_piece G w hsl, NNReal.coe_div, coe_nnValue, coe_nnValue, ← e]
    have hgR : g ∈ w.R := by rw [hwR]; exact hgw
    rw [w.mul g hgR s (H.sub s s.2)]
    have : w.v s ≠ 0 := fun h0 => (w.supp s (H.sub s s.2)).1 h0 hsU
    field_simp
  have bwd : g ∈ (torusGaussPoint H).R → g ∈ w.R := by
    intro hgγ
    obtain ⟨a, s, l0, hsl, hsp, e⟩ := exists_homogeneous_denominator_of_mem_localizationAt H (gaussKernel H) (gaussKernel_isPrime H) hg hgγ
    have hsU : IsUnitIn w.R s := (torusGaussValue_ne_zero_iff_isUnitIn H hsl s.2).1 hsp
    have hge : g = a * (s : K)⁻¹ := by rw [← e]; field_simp [hsU.2.1]
    rw [hge]
    exact w.R.mul_mem (H.sub _ a.2) hsU.2.2
  refine ⟨⟨fun h => (fwd h).1, bwd⟩, ?_⟩
  by_cases h : g ∈ w.R
  · exact (fwd h).2
  · have h' : g ∉ (torusGaussPoint H).R := fun h' => h (bwd h')
    rw [(torusGaussPoint H).junk g h', w.junk g h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toFun_le_torusGaussPoint_sum (H : GaussPointData G w A) (L : Finset (Fin jj → ℤ)) (fl : (Fin jj → ℤ) → K)
    (hfl : ∀ l ∈ L, fl l ∈ A ∧ fl l ∈ G.pc l) : ∀ l ∈ L, w.v (fl l) ≤ (torusGaussPoint H).v (∑ l' ∈ L, fl l') := by
  classical
  intro l hl
  have hD : IsHomogeneousDecomposition G (∑ l' ∈ L, fl l') L (fun l' => if l' ∈ L then fl l' else 0) := by
    refine ⟨fun l' => ?_, Finset.sum_congr rfl fun l' hl' => by simp only [if_pos hl']⟩
    show (if l' ∈ L then fl l' else 0) ∈ G.pc l'
    split_ifs with h
    · exact (hfl l' h).2
    · exact zero_mem _
  rw [torusGaussPoint_toFun_of_mem H (Subalgebra.sum_mem _ fun l' hl' => (hfl l' hl').1), torusGaussValue_eq_sup G w hD]
  have := Finset.le_sup (f := fun l' => nnValue w (if l' ∈ L then fl l' else 0)) hl
  simp only [if_pos hl] at this
  exact_mod_cast this

end TorusGaussPoint

end TorusGaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
