import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CentersOfRestrictions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSeminormPointsCoverOfMoveRefinement

theorem le_of_mem_spec_commRing {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (h : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem boundaryNormEqMonomialOnUntilt : BoundaryNormEqMonomialOnUntilt.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy P hP P' D jl hPr hD hj
  classical
  have : FaithfulSMul Λ yy.tiltData.Kh := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq Λ KV yy.tiltData.Kh]
    exact (algebraMap KV yy.tiltData.Kh).injective.comp (FaithfulSMul.algebraMap_injective Λ KV)
  obtain ⟨w', hw'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq P'
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq P
  have cy := hstd.2.2.1.1 P'.ξ P'.dist
  obtain ⟨hR, -, -, -, hη⟩ := hj
  have hle1 : ∀ f ∈ D.R, w'.v f ≤ 1 := by
    intro f hf
    rw [hw'.2]; unfold UntiltPoint.seminorm; rw [dif_pos (hR ⟨f, hf⟩)]
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨f, hf⟩)
    rw [hη ⟨f, hf⟩ s hs]
    exact_mod_cast (cy.2.2.2.2.2.2 _).2 ⟨_, rfl⟩
  obtain ⟨R', hR'sp, hc'⟩ := ValuativePointProperties.exists_mem_spec_isCentredAt (w := w') (A := D.R)
    (fun x hx => by rw [hw'.1]; exact hR ⟨x, hx⟩) hle1
  have hc'u : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R' := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenteredAt_iff_isCenter hw' R').1 hc'
  have hR'X : R' ∈ yy.tiltData.T.F.X := (yy.tiltData.T.chR D hD).2.1 hR'sp
  obtain ⟨R₀, hR₀, hι1, hι2⟩ := yy.tiltData.clauses.2.2.2.1 R' hR'X
  have hR₀V : R₀ ∈ V := yy.FV_X ▸ hR₀
  have hcP0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := isCenter_of_isRestriction hPr hc'u hι1 hι2
  obtain ⟨⟨W, ⟨J, -, rfl⟩, hVW⟩, -⟩ := hstd.2.2.2.2.2.2.2.1
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd01⟩ := hVW.1 hR₀V
  have hcP1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ := isCenter_of_dominates hcP0 hd01
  have huniq : ∀ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → R = R₁ := fun R hR hc =>
    ValuativePointProperties.eq_of_isCentredAt F.var hR hR₁ ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenteredAt_iff_isCenter hw R).2 hc)
      ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenteredAt_iff_isCenter hw R₁).2 hcP1)
  have hπsub : ∀ f ∈ F.π R₁, f ∈ R₁ := by
    obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := F.var
    have hmem : R₁ ∈ ⋃ A ∈ s, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := hX ▸ hR₁
    obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hch A hAs) (fun R hR => hX ▸ Set.mem_iUnion₂.2 ⟨A, hAs, hR⟩)
    have hAR := le_of_mem_spec_commRing hRA
    intro f hf
    rw [hS R₁ hRA] at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hAR (hSA hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 hx
  have h8 := yy.tiltData.clauses.2.2.2.2.2.2.2.2.1 R' hR'X R₀ hR₀ hι1 hι2
  have h6 := yy.tiltData.clauses.2.2.2.2.2.2.1 R' hR'X
  have hE := h6.symm.trans h8
  rw [yy.FV_X, yy.FV_π] at hE
  obtain ⟨-, ⟨e, -, hxX⟩, -⟩ := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD
  have hDR' := le_of_mem_spec_commRing hR'sp
  have hgR' : (∏ i, yy.tiltData.coord i ^ yy.tiltData.α i) ∈ R' :=
    prod_mem fun a _ => pow_mem (hDR' (by rw [show yy.tiltData.coord a = _ from (hxX a).1.symm]; exact (D.XR (e a)).2)) _
  have hup : ∀ f ∈ F.π R₁, P.seminorm f ≤ P'.seminorm (∏ i, yy.tiltData.coord i ^ yy.tiltData.α i) := by
    intro f hf
    have hfS : f ∈ pullback V (pullback F.X F.π) R₀ := Submodule.subset_span
      ⟨R₀, hR₀V, ⟨le_rfl, subset_rfl⟩, Submodule.subset_span ⟨R₁, hR₁, hd01, hf⟩⟩
    have hm : yy.tiltData.ι f ∈ spanIn R' {∏ i, yy.tiltData.coord i ^ yy.tiltData.α i} := by
      rw [hE]; exact Submodule.subset_span ⟨f, hfS, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
    rw [seminorm_eq_of_isRestriction hPr f, ← hr, Subalgebra.smul_def, smul_eq_mul, ← hw'.2, ← hw'.2,
      w'.mul _ (hc'.1 r.2) _ (hc'.1 hgR')]
    exact mul_le_of_le_one_left (w'.nonneg _) (hc'.2 r r.2).1
  have hS0 : ∀ y ∈ pullback V (pullback F.X F.π) R₀, y ∈ Submodule.span R₀ (F.π R₁) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨R, -, hdR, hyR⟩ := hy
      have hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := isCenter_of_dominates hcP0 hdR
      induction hyR using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨R'', hR'', hd'', hz⟩ := hz
        rw [huniq R'' hR'' (isCenter_of_dominates hcR hd'')] at hz
        exact Submodule.subset_span hz
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul r a _ ha =>
        have e1 : r • a = (⟨r, hdR.1 r.2⟩ : R₀) • a := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [e1]; exact Submodule.smul_mem _ _ ha
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha
  have hgspan : (∏ i, yy.tiltData.coord i ^ yy.tiltData.α i) ∈ Submodule.span R' (yy.tiltData.ι '' F.π R₁) := by
    have hg : (∏ i, yy.tiltData.coord i ^ yy.tiltData.α i) ∈ spanIn R' (yy.tiltData.ι '' pullback V (pullback F.X F.π) R₀) := by
      rw [← hE]; exact Submodule.subset_span rfl
    refine Submodule.span_le.2 ?_ hg
    rintro _ ⟨y, hy, rfl⟩
    have hy' := hS0 y hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha =>
      have e1 : yy.tiltData.ι (r • a) = (⟨yy.tiltData.ι r, hι1 r r.2⟩ : R') • yy.tiltData.ι a := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
      rw [e1]; exact Submodule.smul_mem _ _ ha
  have hset : {τ | ∃ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ F.π R, τ = P.seminorm f} =
      (fun f => P.seminorm f) '' F.π R₁ := by
    ext τ; constructor
    · rintro ⟨R, hR, hc, f, hf, rfl⟩; rw [huniq R hR hc] at hf; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨R₁, hR₁, hcP1, f, hf, rfl⟩
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  rw [hset]
  have hbdd : BddAbove ((fun f => P.seminorm f) '' F.π R₁) :=
    ⟨_, by rintro _ ⟨f, hf, rfl⟩; exact hup f hf⟩
  have hc0 : 0 ≤ P'.seminorm (∏ i, yy.tiltData.coord i ^ yy.tiltData.α i) := by rw [← hw'.2]; exact w'.nonneg _
  have hM0 : 0 ≤ sSup ((fun f => P.seminorm f) '' F.π R₁) :=
    Real.sSup_nonneg (by rintro _ ⟨f, -, rfl⟩; show 0 ≤ P.seminorm f; rw [← hw.2]; exact w.nonneg _)
  apply le_antisymm
  · exact Real.sSup_le (by rintro _ ⟨f, hf, rfl⟩; exact hup f hf) hc0
  · have key : ∀ z ∈ Submodule.span R' (yy.tiltData.ι '' F.π R₁),
        z ∈ w'.R ∧ w'.v z ≤ sSup ((fun f => P.seminorm f) '' F.π R₁) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨f, hf, rfl⟩ := hz
        refine ⟨hc'.1 (hι1 f (hd01.1 (hπsub f hf))), ?_⟩
        rw [hw'.2, ← seminorm_eq_of_isRestriction hPr f]
        exact le_csSup hbdd ⟨f, hf, rfl⟩
      | zero =>
        refine ⟨zero_mem _, ?_⟩
        rw [(w'.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)]
        exact hM0
      | add a b _ _ ha hb =>
        exact ⟨add_mem ha.1 hb.1, (w'.add a ha.1 b hb.1).trans (max_le ha.2 hb.2)⟩
      | smul r a _ ha =>
        rw [Subalgebra.smul_def, smul_eq_mul]
        refine ⟨mul_mem (hc'.1 r.2) ha.1, ?_⟩
        rw [w'.mul _ (hc'.1 r.2) _ ha.1]
        exact (mul_le_of_le_one_left (w'.nonneg _) (hc'.2 r r.2).1).trans ha.2
    have hk := (key _ hgspan).2
    rwa [hw'.2] at hk

end TiltSeminormPointsCoverOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
