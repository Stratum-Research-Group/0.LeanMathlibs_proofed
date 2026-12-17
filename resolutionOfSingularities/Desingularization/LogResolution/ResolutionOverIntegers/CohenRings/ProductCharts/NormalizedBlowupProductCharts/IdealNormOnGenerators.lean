import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ProductChartEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TorusGaussPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.BoundaryTubeLift
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupValuativeSpace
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift

universe u

namespace TorusGaussPoint

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.toFun_one_add_tiltUniformizer_mul_eq_one (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (i : yy.D.ι) (wb : LocalSeminorm kb yy.tiltData.Kb)
    (R : Subalgebra kb yy.tiltData.Kb) (hRi : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (yy.prod.tiltChart i).Rb) (hcent : wb.IsCentredAt R)
    (hRZ : (1 : yy.tiltData.Kb) ∉ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π R) {c : yy.tiltData.Kb} (hc : c ∈ (yy.prod.tiltChart i).Rb) :
    wb.v (1 + (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) * c) = 1 := by
  have hDC := yy.prod.tiltChart_mem i
  obtain ⟨-, -, hRbπ⟩ := yy.tiltData.T.chRb _ hDC
  have hRbR : (yy.prod.tiltChart i).Rb ≤ R := TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec_commRing hRi
  have hπnu : ¬ IsUnitIn R (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) := by
    rintro ⟨-, hne, hinv⟩
    apply hRZ
    rw [hRbπ R hRi]
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hinv⟩, ?_⟩
    rw [Subalgebra.smul_def]
    exact inv_mul_cancel₀ hne
  have hπR : (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) ∈ (yy.prod.tiltChart i).Rb :=
    ((yy.prod.tiltChart i).πRb).2
  have hx : (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) * c ∈ (yy.prod.tiltChart i).Rb :=
    Subalgebra.mul_mem _ hπR hc
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.toFun_one_add_of_lt_one wb (hcent.1 (hRbR hx)) ?_
  rw [wb.mul _ (hcent.1 (hRbR hπR)) _ (hcent.1 (hRbR hc))]
  calc wb.v _ * wb.v c ≤ wb.v _ * 1 :=
        mul_le_mul_of_nonneg_left (hcent.2 c (hRbR hc)).1 (wb.nonneg _)
    _ < 1 := by rw [mul_one]; exact ((hcent.2 _ (hRbR hπR)).2).2 hπnu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.exists_evalVarsAlgHom_eq_localizingElem (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (i : yy.D.ι) :
    ∃ (P0r : MvPolynomial (Fin yy.prod.N1) (yy.prod.tiltChart i).Rb) (c : yy.tiltData.Kb), c ∈ (yy.prod.tiltChart i).Rb ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom yy.ib yy.prod.β (yy.prod.tiltChart i).Rb P0r = yy.prod.hh i ∧
      ((MvPolynomial.coeff 0 P0r : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) =
        1 + (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) * c := by
  obtain ⟨P0, hP0c, hP0, c, hc, hcc⟩ := yy.prod.hh_pol i
  obtain ⟨P0r, hmap⟩ : P0 ∈ Set.range (MvPolynomial.map (yy.prod.tiltChart i).Rb.val.toRingHom) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 ?_
    intro x hx
    have hx' : ∃ d, MvPolynomial.coeff d P0 ≠ 0 ∧ MvPolynomial.coeff d P0 = x := by
      simpa [MvPolynomial.coeffs] using hx
    obtain ⟨d, -, rfl⟩ := hx'
    exact ⟨⟨_, hP0c d⟩, rfl⟩
  refine ⟨P0r, c, hc, ?_, ?_⟩
  · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_apply, hmap, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.aeval_map_eq_evalVars, hP0]
  · rw [← hcc, ← hmap, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_map]; rfl

end TorusGaussPoint

section
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {kb K : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] [Field K] [Algebra kb K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.idealNorm_le_of_toFun_le_on_generators {X : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.BirationalSpace kb K} (hX : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsNormalSeparatedVariety X) {J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb K}
    (hJ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal X J) {A : Subalgebra kb K} (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) (hAX : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A ⊆ X)
    {S : Set K} (hS : ∀ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A, J R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R S)
    (hSA : S ⊆ A) {ζ ζ' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} {R₀ R₀' : Subalgebra kb K} (h0 : R₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A)
    (hc0 : ζ.HasCenterOn R₀) (h0' : R₀' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A) (hc0' : ζ'.HasCenterOn R₀') (hv : ∀ s ∈ S, ζ.v s ≤ ζ'.v s) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm X J ζ ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm X J ζ' := by
  obtain ⟨T, hTf, hTA, ⟨g0, hg0T, -⟩, hT⟩ := hJ A hA hAX
  have hAR₀ : A ≤ R₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec h0
  have hAR₀' : A ≤ R₀' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec h0'
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.valuativePointProperties kb).norm hX (hAX h0) hc0 hTf ⟨g0, hg0T⟩
    (fun x hx => hAR₀ (hTA hx)) (hT R₀ h0)
  obtain ⟨-, hle'⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.valuativePointProperties kb).norm hX (hAX h0') hc0' hTf ⟨g0, hg0T⟩
    (fun x hx => hAR₀' (hTA hx)) (hT R₀' h0')
  set M := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm X J ζ' with hM
  have hM0 : 0 ≤ M := by
    have := hle' 0 (by rw [hS R₀' h0']; exact Submodule.zero_mem _)
    exact le_trans (ζ'.nonneg 0) this
  have hSM : ∀ s ∈ S, ζ.v s ≤ M := fun s hs =>
    (hv s hs).trans (hle' s (by rw [hS R₀' h0']; exact Submodule.subset_span hs))
  have hgJ : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R₀ S := by
    rw [← hS R₀ h0, hT R₀ h0]; exact Submodule.subset_span hgT
  rw [hg]
  have key : ∀ x ∈ Submodule.span R₀ S, x ∈ R₀ ∧ ζ.v x ≤ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hAR₀ (hSA hx), hSM x hx⟩
    | zero =>
      refine ⟨R₀.zero_mem, ?_⟩
      rw [(ζ.supp 0 (hc0.1 R₀.zero_mem)).2 (fun h => h.2.1 rfl)]; exact hM0
    | add x y _ _ hx hy =>
      exact ⟨R₀.add_mem hx.1 hy.1, (ζ.add x (hc0.1 hx.1) y (hc0.1 hy.1)).trans (max_le hx.2 hy.2)⟩
    | smul r x _ hx =>
      refine ⟨?_, ?_⟩
      · rw [Subalgebra.smul_def, smul_eq_mul]; exact R₀.mul_mem r.2 hx.1
      · rw [Subalgebra.smul_def, smul_eq_mul, ζ.mul _ (hc0.1 r.2) _ (hc0.1 hx.1)]
        calc ζ.v r * ζ.v x ≤ 1 * M := mul_le_mul ((hc0.2 r r.2).1) hx.2 (ζ.nonneg x) zero_le_one
          _ = M := one_mul M
  exact (key g hgJ).2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
