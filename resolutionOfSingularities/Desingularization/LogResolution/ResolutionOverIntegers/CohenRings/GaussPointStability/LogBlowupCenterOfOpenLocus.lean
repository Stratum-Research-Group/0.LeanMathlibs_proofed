import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BlowupCenterIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupCenterSpanning
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeTowerExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection (toFun_zero isCentredAt_of_dominates dominates_of_isCentredAt exists_eq_mul_of_mem_spanIn toFun_le_of_mem_spanIn isOpenSubspace_self_of_isNormalVariety exists_dominates_of_mem_normalizedBlowup)
universe u

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {pB : ℕ} [Fact pB.Prime] {κ : Type u} [Field κ] [CharP κ pB]
  {red : k →+* κ} {eB mB : ℕ} {sB : Fin eB → k} {tB : Fin mB → k} {φB : k →+* k}

theorem isSeenMonomiallyTransfers_of_existsLogBlowupCenter (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k pB κ red sB tB φB) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k)
    (hMX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k tB) (hBlowupCenterSpans : ExistsLogBlowupCenterSpanningMonomials k tB) : IsSeenMonomiallyTransfersAcrossBlowups k tB := by
  intro K _ _ _ j F s I r U w hπ hsc hs hI hr hUI hUr hUg hw hc0 hPS
  classical
  obtain ⟨R₀, hR₀U, hc₀⟩ := hc0
  obtain ⟨R, ⟨hRs, hRg⟩, hcR, T, hTM, hIT, hTb⟩ := hPS
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hFrobeniusLiftBase
  have hId := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hFrobeniusLiftBase
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hFrobeniusLiftBase hFN
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hFrobeniusLiftBase
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hFrobeniusLiftBase hFN
  have hXv : IsNormalVariety F.X := F.var
  have hXo : IsOpenSubspace F.X F.X := isOpenSubspace_self_of_isNormalVariety hVr hXv
  have hXm : F.IsBlowupModel F.X := (hM.self F).1
  have hWm : F.IsBlowupModel (normalizedBlowup F.X s) := hM.isModel_blowup hXm hs
  have hIv : IsNormalVariety (normalizedBlowup F.X I) := (hN.var hXv hI.1).1
  have hrv : IsNormalVariety (normalizedBlowup F.X r) := (hN.var hXv hr.1).1
  obtain ⟨RX, hRX, hdRX⟩ := exists_dominates_of_mem_normalizedBlowup hRs
  have hcX : w.IsCentredAt RX := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection.isCentredAt_of_dominates hcR hdRX
  have domX : ∀ {S : Subalgebra k K}, w.IsCentredAt S → (∃ R1 ∈ F.X, Dominates S R1) → Dominates S RX := by
    rintro S hS ⟨R1, h1, hd⟩
    rw [← hP.cen_uniq hXv h1 hRX (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection.isCentredAt_of_dominates hS hd) hcX]; exact hd
  have pullX : ∀ {S : Subalgebra k K} (L : IdealSheaf k K), w.IsCentredAt S → (∃ R1 ∈ F.X, Dominates S R1) →
      pullback F.X L S = spanIn S (L RX) :=
    fun L hS h => hId.pull_at hXv hRX (hP.cen_loc hS) (domX hS h)
  have hNI : 0 < idealNorm F.X I w := hM.pos hXm hXo hI.1 hI.2.2 hw
  obtain ⟨-, -, T0, hT0f, ⟨f0, hf0, -⟩, hIT0⟩ := hId.at_pt hXo hI.1 hRX
  have hT0X : T0 ⊆ RX := fun x hx =>
    (hId.at_pt hXo hI.1 hRX).1 (by rw [hIT0]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn RX T0 hx)
  obtain ⟨⟨g, hgT0, hgv⟩, -⟩ := hP.norm hXv hRX hcX hT0f ⟨f0, hf0⟩ hT0X hIT0
  have hgI : g ∈ I RX := by rw [hIT0]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn RX T0 hgT0
  have hgR : g ∈ pullback F.X I R := by
    rw [pullX I hcR ⟨RX, hRX, hdRX⟩]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R _ hgI
  have hTne : T.Nonempty := by
    by_contra hT
    rw [Finset.not_nonempty_iff_eq_empty] at hT
    have h0 := hIT hgR
    rw [hT, Finset.coe_empty] at h0
    have h00 : g = 0 := by simpa [spanIn] using h0
    rw [hgv, h00, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection.toFun_zero] at hNI; exact lt_irrefl _ hNI
  obtain ⟨V, J, R'', hGS, hRV, hJ, hJm, hR''J, hRR'', hc'', t₀, ht₀, hTt₀⟩ :=
    hBlowupCenterSpans K j F (normalizedBlowup F.X s) R T w hπ hsc hWm hRs hRg hw hcR hTM hTne
  have hdR''X : Dominates R'' RX := dominates_of_isCentredAt hc'' hcX (le_trans hdRX.1 hRR'')
  have ht₀R : t₀ ∈ R := (hTM ht₀).1
  have hIR'' : spanIn R'' (I RX) = spanIn R'' {t₀} := by
    apply Set.Subset.antisymm
    · apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset
      intro x hx
      have h1 : x ∈ spanIn R ↑T :=
        hIT (by rw [pullX I hcR ⟨RX, hRX, hdRX⟩]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R _ hx)
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset hTt₀ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_le hRR'' _ h1)
    · apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      have hgt : g ∈ spanIn R'' {t₀} :=
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset hTt₀ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_le hRR'' _ (hIT hgR))
      obtain ⟨c, hc, hgc, hv⟩ := exists_eq_mul_of_mem_spanIn hc'' (hRR'' ht₀R) hgt
      have hct : w.v t₀ ≤ idealNorm F.X I w := hTb t₀ ht₀
      have hcu : IsUnitIn R'' c := by
        by_contra hn
        have hlt : w.v c < 1 := (hc''.2 c hc).2.mpr hn
        have hlt2 : w.v g < idealNorm F.X I w := by
          rw [hv]
          calc w.v c * w.v t₀ ≤ w.v c * idealNorm F.X I w := mul_le_mul_of_nonneg_left hct (w.nonneg c)
            _ < 1 * idealNorm F.X I w := mul_lt_mul_of_pos_right hlt hNI
            _ = idealNorm F.X I w := one_mul _
        rw [hgv] at hlt2; exact lt_irrefl _ hlt2
      have ht₀g : t₀ = c⁻¹ * g := by
        rw [hgc, ← mul_assoc, inv_mul_cancel₀ hcu.2.1, one_mul]
      rw [ht₀g]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mul_mem_spanIn hcu.2.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R'' _ hgI)
  have hnV : IsNormalVariety (normalizedBlowup V J) := (hN.var hGS.2.2.1 hJ).1
  obtain ⟨A'', hA'', hR''A, -⟩ := hVr.pt hnV hR''J
  have hnorm'' : IsNormal R'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.isNormal_of_mem_spec hA''.2.2 hR''A
  obtain ⟨R', hR'I, hd'⟩ := hN.up hXv hI.1 hRX (hP.cen_loc hc'') hnorm'' hdR''X ⟨t₀, hIR''⟩
  rw [hP.cen_uniq hIv hR'I (hUI.1 hR₀U) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection.isCentredAt_of_dominates hc'' hd') hc₀] at hd'
  obtain ⟨gr, hgr⟩ := (hN.var hXv hr.1).2.2.1 R₀ (hUr.1 hR₀U)
  have hd0X : Dominates R₀ RX := domX hc₀ (exists_dominates_of_mem_normalizedBlowup (hUr.1 hR₀U))
  have hpr0 : pullback F.X r R₀ = spanIn R₀ (r RX) := hId.pull_at hXv hRX (hP.cen_loc hc₀) hd0X
  have hgr0 : gr ∈ R₀ := by
    have h1 : gr ∈ pullback F.X r R₀ := by rw [hgr]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R₀ _ (Set.mem_singleton gr)
    rw [hpr0] at h1
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_subset (fun x hx => hd0X.1 ((hId.at_pt hXo hr.1 hRX).1 hx)) h1
  have hrR'' : spanIn R'' (r RX) = spanIn R'' {gr} := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hd'.1 (r RX), ← hpr0, hgr, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hd'.1]
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup F.X r) F.X := fun R1 h => exists_dominates_of_mem_normalizedBlowup h
  obtain ⟨⟨g', hg', hvg'⟩, -⟩ := hP.norm hrv (hUr.1 hR₀U) hc₀ (Set.finite_singleton gr)
    (Set.singleton_nonempty gr) (Set.singleton_subset_iff.2 hgr0) hgr
  rw [Set.mem_singleton_iff.1 hg'] at hvg'
  have hNr : idealNorm F.X r w = w.v gr := by
    rw [← hvg']; exact (hP.norm_pull hXv hrv hOv hr.1 ⟨R₀, hUr.1 hR₀U, hc₀⟩).symm
  have hNrpos : 0 < idealNorm F.X r w := hM.pos hXm hXo hr.1 hr.2.2 hw
  have hgrne : gr ≠ 0 := fun h => by rw [hNr, h, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection.toFun_zero] at hNrpos; exact lt_irrefl _ hNrpos
  have hgrM : gr ∈ boundaryMonoid (pullback F.X F.π) R'' := by
    refine ⟨hd'.1 hgr0, hgrne, ?_⟩
    rw [pullX F.π hc'' ⟨RX, hRX, hdR''X⟩]
    refine subset_trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono ?_) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape.spanIn_radicalIn_subset R'' gr)
    intro x hx
    have hπX : pullback F.X F.π RX = F.π RX := hId.pull_self hXv F.idl hRX
    have hx' : x ∈ radicalIn RX (r RX) := hr.2.2 RX hRX (by rw [hπX]; exact hx)
    obtain ⟨hxR, n, hn⟩ := hx'
    refine ⟨hdR''X.1 hxR, n, ?_⟩
    rw [← hrR'']; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_le hdR''X.1 _ hn
  have hprR : IsPrincipalAt (pullback F.X F.π) R := by
    obtain ⟨gπ, hgπ⟩ := hπ RX hRX
    exact ⟨gπ, by rw [pullX F.π hcR ⟨RX, hRX, hdRX⟩, hgπ, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hdRX.1]⟩
  obtain ⟨-, -, Sr, hSrf, -, hrSr⟩ := hId.at_pt hXo hr.1 hRX
  have hSrX : Sr ⊆ RX := fun x hx =>
    (hId.at_pt hXo hr.1 hRX).1 (by rw [hrSr]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn RX Sr hx)
  have key : ∀ f ∈ Sr, ∃ Tf : Finset K, (↑Tf : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R ∧ f ∈ spanIn R ↑Tf ∧
      ∀ t ∈ Tf, w.v t ≤ idealNorm F.X r w := by
    intro f hf
    obtain ⟨Tf, hTff, hTfM, hfT, hper⟩ := hMX K F.X F.π V J F.p F.p_prime F.p_nonunit F.pπ hsc hGS hJ hJm R hRV
      (Or.inl hprR) f (hdRX.1 (hSrX hf))
    have hfr : f ∈ r RX := by rw [hrSr]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn RX Sr hf
    have hfg : f ∈ spanIn R'' {gr} := by
      rw [← hrR'']; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R'' _ hfr
    have hsub := hper R'' hR''J hRR'' {gr} (Set.singleton_subset_iff.2 hgrM) hfg
    refine ⟨hTff.toFinset, by rw [Set.Finite.coe_toFinset]; exact hTfM,
      by rw [Set.Finite.coe_toFinset]; exact hfT, ?_⟩
    intro t ht
    rw [Set.Finite.mem_toFinset] at ht
    rw [hNr]; exact toFun_le_of_mem_spanIn hc'' (hd'.1 hgr0) (hsub ht)
  choose! Tf hTf using key
  refine ⟨R, ⟨hRs, hRg⟩, hcR, hSrf.toFinset.biUnion Tf, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨f, hf, htf⟩ := Finset.mem_biUnion.1 ht
    exact (hTf f ((Set.Finite.mem_toFinset hSrf).1 hf)).1 htf
  · rw [pullX r hcR ⟨RX, hRX, hdRX⟩, hrSr, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hdRX.1]
    apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset
    intro f hf
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono ?_ (hTf f hf).2.1
    intro t ht
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨f, (Set.Finite.mem_toFinset hSrf).2 hf, ht⟩)
  · intro t ht
    obtain ⟨f, hf, htf⟩ := Finset.mem_biUnion.1 ht
    exact (hTf f ((Set.Finite.mem_toFinset hSrf).1 hf)).2.2 t htf

theorem existsLogBlowupCenter_of_logRegularLocusOpen (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k pB κ red sB tB φB) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k)
    (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tB) : ExistsLogBlowupCenterSpanningMonomials k tB := by
  intro K _ _ _ j F W R T w hπ hsc hWm hRW hRg hw hcR hTM hTne
  classical
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hFrobeniusLiftBase
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hFrobeniusLiftBase
  have hId := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hFrobeniusLiftBase
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hFrobeniusLiftBase hFN
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hFrobeniusLiftBase
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hFrobeniusLiftBase hFN
  obtain ⟨hWv, -, hWX, hπq, htubeW, -⟩ := hM.var hWm
  have hWpr : ∀ R' ∈ W, IsPrincipalAt (pullback F.X F.π) R' := fun R' hR' => by
    obtain ⟨I, hIq, hWI⟩ := id hWm
    subst hWI
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_pullback_boundaryIdeal_of_mem_normalizedBlowup hB hVr hId hN hπ hIq.1 R' hR'
  obtain ⟨normalChart, hA0, hRA0, hA0g⟩ :=
    ((hGO K j F hsc W hWm).1 fun R' hR' _ => Or.inl (hWpr R' hR')).2 R ⟨hRW, hRg⟩
  have hA0W : spec normalChart ⊆ W := fun R' h => (hA0g h).1
  obtain ⟨Sπ, hSπf, hSπA, ⟨s0, hs0, -⟩, hSπ⟩ := hπq.1 normalChart hA0 hA0W
  have hA0R : normalChart ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hRA0
  have hwit : ∀ s ∈ Sπ, ∀ t ∈ T, ∃ n : ℕ, ∃ c ∈ R, s ^ n = c * t := by
    intro s hs t ht
    have hsR : s ∈ pullback F.X F.π R := by rw [hSπ R hRA0]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R Sπ hs
    obtain ⟨-, n, hn⟩ := (hTM ht).2.2 hsR
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show s ^ n ∈ Submodule.span R {t} from hn)
    exact ⟨n, c, c.2, by rw [← hc, Subalgebra.smul_def, smul_eq_mul]⟩
  choose! nw cw hcw using hwit
  set C : Set K := ↑T ∪ (fun q : K × K => cw q.1 q.2) '' (Sπ ×ˢ ↑T) with hCdef
  have hCf : C.Finite := (T.finite_toSet).union ((hSπf.prod T.finite_toSet).image _)
  have hCR : C ⊆ R := by
    rintro x (hx | ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩)
    · exact (hTM hx).1
    · exact (hcw s hs t ht).1
  obtain ⟨f, hfA0, hfU, hCaway⟩ := hB.spread hRA0 hCf hCR
  obtain ⟨hA, hspecA⟩ := hB.away_chart hA0 hfA0 hfU.2.1
  have hRA : R ∈ spec (away normalChart f) := by rw [hspecA]; exact ⟨hRA0, hfU⟩
  have hAA0 : spec (away normalChart f) ⊆ spec normalChart := by rw [hspecA]; exact fun R' h => h.1
  have hA0A : normalChart ≤ away normalChart f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hTmono : ∀ R' ∈ spec (away normalChart f), (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R' := by
    intro R' hR' t ht
    have hAR' : away normalChart f ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hR'
    refine ⟨hAR' (hCaway (Or.inl ht)), (hTM ht).2.1, ?_⟩
    rw [hSπ R' (hAA0 hR')]
    refine subset_trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono ?_) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape.spanIn_radicalIn_subset R' t)
    intro s hs
    refine ⟨hAR' (hA0A (hSπA hs)), nw s t, ?_⟩
    rw [(hcw s hs t ht).2]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mul_mem_spanIn (hAR' (hCaway (Or.inr ⟨(s, t), ⟨hs, ht⟩, rfl⟩)))
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R' _ (Set.mem_singleton t))
  have hVv : IsNormalVariety (spec (away normalChart f)) := hVr.spec_var hA
  have hGS : IsGoodOverBase F.X F.π (spec (away normalChart f)) :=
    ⟨F.var, F.idl, hVv, fun R' h => hWX.1 R' (hA0W (hAA0 h)), fun R' h => (hA0g (hAA0 h)).2⟩
  have hTA : (↑T : Set K) ⊆ away normalChart f := fun t ht => hCaway (Or.inl ht)
  obtain ⟨t1, ht1⟩ := hTne
  have hJ : IsCoherentIdeal (spec (away normalChart f)) (fun R' => spanIn R' ↑T) :=
    hId.loc fun R' hR' => ⟨away normalChart f, ↑T, hA, hR', ⟨hTA, fun _ _ => rfl⟩, t1, ht1, (hTM ht1).2.1⟩
  have hJm : ∀ R' ∈ spec (away normalChart f), IsMonomialIdealAt (pullback F.X F.π) (fun R' => spanIn R' ↑T) R' := by
    intro R' hR'
    show spanIn R' ↑T = spanIn R' (spanIn R' ↑T ∩ boundaryMonoid (pullback F.X F.π) R')
    apply Set.Subset.antisymm
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono fun t ht => ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R' _ ht, hTmono R' hR' ht⟩
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset fun x hx => hx.1
  obtain ⟨t₀, ht₀, ht₀max⟩ := T.exists_max_image (fun t => w.v t) ⟨t1, ht1⟩
  have hwpos : 0 < idealNorm W (pullback F.X F.π) w :=
    hM.pos hWm (isOpenSubspace_self_of_isNormalVariety hVr hWv) hπq.1 hπq.2.2 (by rw [htubeW]; exact hw)
  have hSπR : Sπ ⊆ R := fun x hx => hA0R (hSπA hx)
  obtain ⟨⟨x, hxS, hxv⟩, -⟩ := hP.norm hWv hRW hcR hSπf ⟨s0, hs0⟩ hSπR (hSπ R hRA0)
  have hxpos : 0 < w.v x := by rw [← hxv]; exact hwpos
  have hpow : ∀ (y : K) (n : ℕ), y ∈ w.R → w.v (y ^ n) = w.v y ^ n := by
    intro y n hy
    induction n with
    | zero => simp [w.one]
    | succ n ih => rw [pow_succ, w.mul _ (pow_mem hy n) _ hy, ih, pow_succ]
  have ht₀pos : 0 < w.v t₀ := by
    obtain ⟨hcR', hxe⟩ := hcw x hxS t₀ ht₀
    have hxw : x ∈ w.R := hcR.1 (hSπR hxS)
    have h1 : w.v (x ^ nw x t₀) = w.v (cw x t₀) * w.v t₀ := by
      rw [hxe]; exact w.mul _ (hcR.1 hcR') _ (hcR.1 (hTM ht₀).1)
    rw [hpow x _ hxw] at h1
    by_contra hle
    rw [not_lt] at hle
    have h0 : w.v t₀ = 0 := le_antisymm hle (w.nonneg _)
    rw [h0, mul_zero] at h1
    exact (pow_pos hxpos _).ne' h1
  have ht₀w : t₀ ∈ w.R := hcR.1 (hTM ht₀).1
  have ht₀U : IsUnitIn w.R t₀ := by
    by_contra hn; exact ht₀pos.ne' ((w.supp t₀ ht₀w).2 hn)
  obtain ⟨Ax, hAx, hwAx, -⟩ := hVr.pt F.var hw.1
  have hnw : IsNormal w.R := (hB.pt ⟨Ax, hAx, hwAx⟩).2.1
  have hRball : R ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.closedUnitBall w := fun y hy => ⟨hcR.1 hy, (hcR.2 y hy).1⟩
  have hblc : normalizedBlowupChart R ↑T t₀ ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.closedUnitBall w :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.normalizedBlowupChart_le_closedUnitBall hB w hnw hRball (fun t ht => (hTM ht).1) (fun t ht => ht₀max t ht) ht₀U ht₀pos
  obtain ⟨R'', hR''b, hc''⟩ := hP.cen_ex (fun y hy => (hblc hy).1) (fun y hy => (hblc hy).2)
  have hR''V := (hN.at_pt hVv hJ hRA rfl).2 ⟨t₀, ht₀, (hTM ht₀).2.1, hR''b⟩
  refine ⟨spec (away normalChart f), fun R' => spanIn R' ↑T, R'', hGS, hRA, hJ, hJm, hR''V.1, hR''V.2, hc'', t₀, ht₀, ?_⟩
  intro t ht
  have hq : t / t₀ ∈ R'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hR''b (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.div_mem_normalizedBlowupChart R t₀ ht)
  have hteq : t = (t / t₀) * t₀ := by rw [div_mul_cancel₀ t (hTM ht₀).2.1]
  rw [hteq]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mul_mem_spanIn hq (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R'' _ (Set.mem_singleton t₀))

theorem isSeenMonomiallyTransfers_of_logRegularLocusOpen (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k pB κ red sB tB φB) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k)
    (hMX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k tB) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tB) : IsSeenMonomiallyTransfersAcrossBlowups k tB :=
  isSeenMonomiallyTransfers_of_existsLogBlowupCenter hFrobeniusLiftBase hFN hMX (existsLogBlowupCenter_of_logRegularLocusOpen hFrobeniusLiftBase hFN hGO)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeTowerExtension
