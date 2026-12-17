import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.GaussPointLocalization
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_ne_zero_of_not_mem (H : GaussPointData G w A) {s : A} (hs : s ∉ gaussKernel H) : torusGaussValue G w (s : K) ≠ 0 := hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isFractionRep_mul (H : GaussPointData G w A) {x y : K} {a s b t : A} (h1 : IsFractionRep H x a s) (h2 : IsFractionRep H y b t) :
    IsFractionRep H (x * y) (a * b) (s * t) := by
  refine ⟨fun h => ((gaussKernel_isPrime H).mem_or_mem h).elim h1.1 h2.1, ?_⟩
  push_cast
  rw [← h1.2, ← h2.2]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isFractionRep_add (H : GaussPointData G w A) {x y : K} {a s b t : A} (h1 : IsFractionRep H x a s) (h2 : IsFractionRep H y b t) :
    IsFractionRep H (x + y) (a * t + b * s) (s * t) := by
  refine ⟨fun h => ((gaussKernel_isPrime H).mem_or_mem h).elim h1.1 h2.1, ?_⟩
  push_cast
  rw [← h1.2, ← h2.2]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isUnitIn_iff_not_mem_gaussKernel (H : GaussPointData G w A) {x : K} {a s : A} (h : IsFractionRep H x a s) :
    IsUnitIn (localizationAt A (gaussKernel H)) x ↔ a ∉ gaussKernel H := by
  have hs0 : (s : K) ≠ 0 := fun h0 => h.1 (by rw [mem_gaussKernel_iff, h0, torusGaussValue_zero])
  have hxe : x = a * (s : K)⁻¹ := by rw [← h.2]; field_simp
  constructor
  · rintro ⟨-, hx0, hxi⟩ ha
    obtain ⟨b, t, ht, e⟩ := exists_mul_eq_of_mem_localizationAt A (gaussKernel H) (gaussKernel_isPrime H) hxi
    have e2 : ((a * b : A) : K) = ((s * t : A) : K) := by
      push_cast
      rw [← e, ← h.2]
      field_simp
    have e3 : a * b = s * t := Subtype.ext e2
    have hmem : s * t ∈ gaussKernel H := by rw [← e3]; exact Ideal.mul_mem_right _ _ ha
    exact ((gaussKernel_isPrime H).mem_or_mem hmem).elim h.1 ht
  · intro ha
    have ha0 : (a : K) ≠ 0 := fun h0 => ha (by rw [mem_gaussKernel_iff, h0, torusGaussValue_zero])
    refine ⟨mem_localizationAt_of_isFractionRep H h, by rw [hxe]; exact mul_ne_zero ha0 (inv_ne_zero hs0), ?_⟩
    rw [hxe, mul_inv, inv_inv]
    exact Subalgebra.mul_mem _ (isUnitIn_localizationAt A (gaussKernel H) ha).2.2 (le_localizationAt A _ s.2)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussPoint (H : GaussPointData G w A) : LocalSeminorm k K where
  R := localizationAt A (gaussKernel H)
  v := gaussValue H
  junk x hx := by
    unfold gaussValue
    rw [dif_neg]
    rintro ⟨a, s, h⟩
    exact hx (mem_localizationAt_of_isFractionRep H h)
  nonneg x := by
    unfold gaussValue
    split_ifs
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  one := by rw [gaussValue_of_mem H A.one_mem, torusGaussValue_one]; rfl
  mul x hx y hy := by
    obtain ⟨a, s, h1⟩ := exists_isFractionRep_of_mem H hx
    obtain ⟨b, t, h2⟩ := exists_isFractionRep_of_mem H hy
    rw [gaussValue_eq_div H (isFractionRep_mul H h1 h2), gaussValue_eq_div H h1, gaussValue_eq_div H h2, ← NNReal.coe_mul]
    congr 1
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, H.torusGaussValue_mul a.2 b.2, H.torusGaussValue_mul s.2 t.2, mul_div_mul_comm]
  add x hx y hy := by
    obtain ⟨a, s, h1⟩ := exists_isFractionRep_of_mem H hx
    obtain ⟨b, t, h2⟩ := exists_isFractionRep_of_mem H hy
    rw [gaussValue_eq_div H (isFractionRep_add H h1 h2), gaussValue_eq_div H h1, gaussValue_eq_div H h2, ← NNReal.coe_max, NNReal.coe_le_coe]
    have hs := torusGaussValue_ne_zero_of_not_mem H h1.1
    have ht := torusGaussValue_ne_zero_of_not_mem H h2.1
    have hst : 0 < torusGaussValue G w (s : K) * torusGaussValue G w (t : K) := mul_pos (pos_iff_ne_zero.2 hs) (pos_iff_ne_zero.2 ht)
    rw [Subalgebra.coe_mul, H.torusGaussValue_mul s.2 t.2, div_le_iff₀ hst]
    have hN := H.torusGaussValue_add_le (A.mul_mem a.2 t.2) (A.mul_mem b.2 s.2)
    rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]
    rw [H.torusGaussValue_mul a.2 t.2, H.torusGaussValue_mul b.2 s.2] at hN
    refine hN.trans (max_le ?_ ?_)
    · calc torusGaussValue G w a * torusGaussValue G w t = torusGaussValue G w a / torusGaussValue G w s * (torusGaussValue G w s * torusGaussValue G w t) := by
            field_simp
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
    · calc torusGaussValue G w b * torusGaussValue G w s = torusGaussValue G w b / torusGaussValue G w t * (torusGaussValue G w s * torusGaussValue G w t) := by
            field_simp
        _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  triv c := by
    rw [gaussValue_of_mem H (A.algebraMap_mem c)]
    exact_mod_cast torusGaussValue_algebraMap_le_one (G := G) w c
  supp x hx := by
    obtain ⟨a, s, h⟩ := exists_isFractionRep_of_mem H hx
    rw [isUnitIn_iff_not_mem_gaussKernel H h, not_not, gaussValue_eq_div H h, mem_gaussKernel_iff, NNReal.coe_eq_zero, div_eq_zero_iff]
    constructor
    · rintro (h0 | h0)
      · exact h0
      · exact absurd h0 (torusGaussValue_ne_zero_of_not_mem H h.1)
    · exact Or.inl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussPoint_point (H : GaussPointData G w A) : (torusGaussPoint H).R = localizationAt A (gaussKernel H) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussPoint_toFun_of_mem (H : GaussPointData G w A) {x : K} (hx : x ∈ A) : (torusGaussPoint H).v x = torusGaussValue G w x := gaussValue_of_mem H hx

end TorusGaussPoint

end TorusGaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
