import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueMapLifting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem isOpenSubspace_self {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hWs] at hR'
  obtain ⟨A, hAs, hRA⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hR'
  refine ⟨A, hs A hAs, hRA, fun R' hR' => ?_⟩
  rw [hWs]
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨A, hAs, hR'⟩

theorem isLocalSubalgebra_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, -, P, hP, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP

theorem idealNorm_liftAlongResidueMap (hρ : IsResidueMap O ρ) (hO : IsValuationSubalgebra O) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSeminormProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IdealSheafAxioms k) {W : PointSpace k K}
    (hW : IsNormalVariety W) {JW : IdealSheaf k K} (hJW : IsCoherentIdeal W JW) {XH : PointSpace k KH} (hXH : IsNormalVariety XH)
    {Rw : Subalgebra k K} (hRwW : Rw ∈ W) (hRO : Rw ≤ O) (hl : IsLocalSubalgebra Rw) (w' : LocalSeminorm k KH)
    (hres : residueSubalgebra O ρ Rw = w'.R) {S0 : Subalgebra k KH} (hS0 : S0 ∈ XH) (hc0 : w'.IsCentredAt S0)
    {R1 : Subalgebra k K} (hR1 : R1 ∈ W) (hR1O : R1 ≤ O) (hd : Dominates S0 (residueSubalgebra O ρ R1)) :
    idealNorm W JW (liftAlongResidueMap hρ hRO hl w' hres) = idealNorm XH (pullbackAlong W O ρ JW) w' := by
  set w := liftAlongResidueMap hρ hRO hl w' hres
  have hl' : IsLocalSubalgebra w'.R := hP.loc w'
  have hl1 : IsLocalSubalgebra R1 := isLocalSubalgebra_of_mem hW hR1
  have hcw : w.IsCentredAt R1 := liftAlongResidueMap_isCentredAt_of_dominates hρ hO hW hRwW hRO hl w' hres hl' hR1 hR1O hl1 hd hc0
  obtain ⟨hJsub, -, T, hTf, ⟨g0, hg0T, hg00⟩, hJT⟩ := hI.at_pt (isOpenSubspace_self hW) hJW hR1
  have hTR : T ⊆ R1 := fun t ht => hJsub (hJT ▸ Submodule.subset_span ht)
  obtain ⟨⟨g, hgT, hg⟩, hbd⟩ := hP.norm hW hR1 hcw hTf ⟨g0, hg0T⟩ hTR hJT
  set M := idealNorm W JW w
  have hM0 : 0 ≤ M := by rw [hg]; exact w.nonneg g
  have hS0l : IsLocalSubalgebra S0 := hP.cen_loc hc0
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hS0l
  obtain ⟨V, hV, hVd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.exists_valuation_subalgebra_dominates S0
  have hub : ∀ f ∈ pullbackAlong W O ρ JW S0, f ∈ w'.R ∧ w'.v f ≤ M := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, RY, hRY, hRYO, hxJ, hRYS, rfl⟩ := hz
      have hresY : residueSubalgebra O ρ RY ≤ S0 := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
        exact hRYS y hy
      have hle : RY ≤ R1 := le_of_residueSubalgebra_le_of_dominates hρ hO hW hRY hR1 hRYO hR1O hl1 hV (hresY.trans hVd.1)
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.dominates_trans hVd hd)
      have hx1 : (x : K) ∈ JW R1 := by
        rw [hI.gen hW hJW hRY hR1 hle]; exact Submodule.subset_span hxJ
      have hxR : (x : K) ∈ Rw := hcw.1 (hJsub hx1)
      have e := liftAlongResidueMap_apply hρ hRO hl w' hres hxR
      refine ⟨map_mem_point_of_residueSubalgebra_eq hRO hres hxR, ?_⟩
      have : w'.v (ρ x) = w.v x := e.symm
      rw [this]; exact hbd _ hx1
    | zero => exact ⟨zero_mem _, by rw [(w'.supp 0 (zero_mem _)).2 fun h => h.2.1 rfl]; exact hM0⟩
    | add x y _ _ hx hy =>
      exact ⟨add_mem hx.1 hy.1, (w'.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
    | smul a x _ hx =>
      have haR : (a : KH) ∈ w'.R := hc0.1 a.2
      refine ⟨mul_mem haR hx.1, ?_⟩
      show w'.v ((a : KH) * x) ≤ M
      rw [w'.mul _ haR _ hx.1]
      calc w'.v a * w'.v x ≤ 1 * M :=
            mul_le_mul (hc0.2 _ a.2).1 hx.2 (w'.nonneg _) zero_le_one
        _ = M := one_mul M
  have hgO : (g : K) ∈ O := hR1O (hTR hgT)
  have hgmem : ρ ⟨g, hgO⟩ ∈ pullbackAlong W O ρ JW S0 := by
    apply Submodule.subset_span
    exact ⟨⟨g, hgO⟩, R1, hR1, hR1O, hJT ▸ Submodule.subset_span hgT, fun y hy => hd.1 (apply_mem_residueSubalgebra hR1O hy), rfl⟩
  have hgv : w'.v (ρ ⟨g, hgO⟩) = M := by
    rw [hg]; exact (liftAlongResidueMap_apply hρ hRO hl w' hres (hcw.1 (hTR hgT))).symm
  symm
  unfold idealNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨S0, hS0, hc0, _, hgmem, hgv.symm⟩, ?_⟩
  rintro t ⟨S, hS, hc, f, hf, rfl⟩
  have hSS : S = S0 := hP.cen_uniq hXH hS hS0 hc hc0
  subst hSS
  exact (hub f hf).2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift
