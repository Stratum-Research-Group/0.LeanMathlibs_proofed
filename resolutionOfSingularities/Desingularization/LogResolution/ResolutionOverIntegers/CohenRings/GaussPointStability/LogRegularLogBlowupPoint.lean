import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightedSumModel
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryMonoidSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularLocalStatement
universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {mt : ℕ} {tΛ : Fin mt → k}

theorem isLogRegularPrincipal_of_dominates_of_isMonomialIdealAt (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hi : IdealSheafProperties k) (hv : VarietyProperties k) (hn : NormalizedBlowupProperties k) (hlb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint k tΛ)
    (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tΛ) {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tΛ) (hpr : ∀ R ∈ F.X, IsPrincipalAt F.π R) {I m : IdealSheaf k K} (hIq : F.IsAdmissibleIdeal F.X I) (hm0 : IsCoherentIdeal F.X m) {R0 R R' : Subalgebra k K}
    (hR0 : R0 ∈ F.X) (hRV : R ∈ normalizedBlowup F.X I) (hRR0 : Dominates R R0) (hgood : IsLogRegularPrincipal (pullback F.X F.π) R)
    (hmono : IsMonomialIdealAt (pullback F.X F.π) (pullback F.X m) R) (hR'm : R' ∈ normalizedBlowup F.X m) (hdom : Dominates R' R) :
    IsLogRegularPrincipal (pullback F.X F.π) R' := by
  have hI : IsCoherentIdeal F.X I := hIq.1
  have hVv : IsNormalVariety (normalizedBlowup F.X I) := (hn.var F.var hI).1
  have hov : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup F.X I) F.X := (hn.var F.var hI).2.1.1
  have hm : IsCoherentIdeal (normalizedBlowup F.X I) (pullback F.X m) := (hi.pull_idl F.var (isOpenSubspace_self hVv) hov hm0).1
  have hR'0 : R' ∈ normalizedBlowup (normalizedBlowup F.X I) (pullback F.X m) := mem_normalizedBlowup_normalizedBlowup_of_dominates hb hi hv hn F.var hI hm0 hR0 hRV hRR0 hR'm hdom
  obtain ⟨⟨C⟩, g, hg⟩ := hgood
  have hptR : IsChartPoint R := isChartPoint_of_isNormalVariety hVv hRV
  have hptR' : IsChartPoint R' := isChartPoint_of_isNormalVariety (hn.var hVv hm).1 hR'0
  have hlocR := (hb.pt hptR).1
  have hlocR' := (hb.pt hptR').1
  have e1 : pullback F.X F.π R = spanIn R (F.π R0) := hi.pull_at F.var hR0 hlocR hRR0
  have e2 : pullback F.X F.π R' = spanIn R' (F.π R0) := hi.pull_at F.var hR0 hlocR' (dominates_trans hdom hRR0)
  have e3 : pullback F.X F.π R' = spanIn R' (pullback F.X F.π R) := by rw [e2, e1, spanIn_spanIn_of_le hdom.1]
  have hnoeth : IsNoetherianRing R := (hb.pt hptR).2.2.2.1
  obtain ⟨T, hTsub, hTfin, hTspan⟩ :=
    hb.fin_span (A := R) (S := pullback F.X m R ∩ boundaryMonoid (pullback F.X F.π) R) hnoeth (fun x hx => hx.2.1)
  have hmR : pullback F.X m R = spanIn R T := by rw [hTspan]; exact hmono
  have hex : ∀ t ∈ T, ∃ a, a ∈ C.Q ∧ ∃ u, IsUnitIn R u ∧ t = u * LocalToricChart.monomial C.e a := by
    intro t ht
    obtain ⟨-, h1, h2, h3⟩ := hTsub ht
    exact C.mono t h1 h2 h3
  choose! ex hexQ u hu hteq using hex
  have hmR' : pullback F.X m R = spanIn R ((fun t => LocalToricChart.monomial C.e (ex t)) '' T) :=
    hmR.trans (spanIn_eq_spanIn_image_of_unit_mul _ (fun t ht => ⟨u t, hu t ht, hteq t ht⟩))
  obtain ⟨s, ⟨t0, ht0, rfl⟩, -, hR's⟩ := (hn.at_pt hVv hm hRV hmR').1 ⟨hR'0, hdom.1⟩
  set l := hTfin.toFinset.toList with hl
  have hlT : ∀ x ∈ l, x ∈ T := fun x hx => by
    rw [hl, Finset.mem_toList, Set.Finite.mem_toFinset] at hx; exact hx
  set q : ℕ → Fin C.r → ℤ := consSeq (ex t0) (fun i => ex (l.getD i t0)) with hq
  have hqQ : ∀ i, q i ∈ C.Q := by
    intro i
    cases i with
    | zero => exact hexQ t0 ht0
    | succ i => exact hexQ _ (list_getD_mem_of_forall_mem hlT ht0 i)
  have hset : (fun f => f / LocalToricChart.monomial C.e (ex t0)) '' ((fun t => LocalToricChart.monomial C.e (ex t)) '' T) =
      (fun i => LocalToricChart.monomial C.e (q i - q 0)) '' Set.Iic l.length := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have htl : t ∈ l := by rw [hl, Finset.mem_toList, Set.Finite.mem_toFinset]; exact ht
      obtain ⟨i, hi, hli⟩ := List.getElem_of_mem htl
      refine ⟨i + 1, by simp only [Set.mem_Iic]; omega, ?_⟩
      simp only [hq, consSeq_zero, consSeq_succ]
      rw [List.getD_eq_getElem _ _ hi, hli, monomial_sub]
    · rintro ⟨i, -, rfl⟩
      cases i with
      | zero => exact ⟨_, ⟨t0, ht0, rfl⟩, by simp only [hq, consSeq_zero]; rw [monomial_sub]⟩
      | succ i =>
        exact ⟨_, ⟨l.getD i t0, list_getD_mem_of_forall_mem hlT ht0 i, rfl⟩, by simp only [hq, consSeq_zero, consSeq_succ]; rw [monomial_sub]⟩
  have hspec : R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin k ((R : Set K) ∪
      (fun i => LocalToricChart.monomial C.e (q i - q 0)) '' Set.Iic l.length))) := by
    unfold normalizedBlowupChart at hR's; rw [hset] at hR's; exact hR's
  have hπsub : pullback F.X F.π R ⊆ R := by
    rw [e1]
    refine LogBlowupSequence.spanIn_subset_of_subset (fun x hx => hRR0.1 ?_)
    have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ h => hv.pt F.var h⟩
    exact (hi.at_pt hXX F.idl hR0).1 hx
  obtain ⟨A, hAc, hRA, hAg⟩ := ((hGO K j F hsc (normalizedBlowup F.X I) ⟨I, hIq, rfl⟩).1
    (fun R₂ h₂ _ => Or.inl (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_pullback_boundaryIdeal_of_mem_normalizedBlowup hb hv hi hn hpr hI R₂ h₂))).2 R ⟨hRV, ⟨C⟩⟩
  have hπV : IsCoherentIdeal (normalizedBlowup F.X I) (pullback F.X F.π) := (hi.pull_idl F.var (isOpenSubspace_self hVv) hov F.idl).1
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hπV A hAc (fun R₂ h₂ => (hAg h₂).1)
  have hpA : ∀ R₂ ∈ spec A, ((F.p : ℕ) : K) ∈ pullback F.X F.π R₂ := by
    intro R₂ h₂
    obtain ⟨R₃, hR₃, hd₃⟩ := hov R₂ (hAg h₂).1
    exact Submodule.subset_span ⟨R₃, hR₃, hd₃, F.pπ R₃ hR₃⟩
  have hgood' : IsLogRegular (pullback F.X F.π) R' :=
    hlb K (pullback F.X F.π) A R R' F.p F.p_prime F.p_nonunit hAc hRA ⟨S, hSfin, hSA, hSgen⟩ hpA
      (fun R₂ h₂ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.algebraMap_mem_pullback_boundaryIdeal_of_mem_normalizedBlowup hn hsc hI R₂ (hAg h₂).1) (fun R₂ h₂ => (hAg h₂).2)
      hptR' (fun f hf => by rw [e3]; exact subset_spanIn _ _ hf) e3.subset ⟨g, hg⟩ C q l.length hqQ hspec
  refine ⟨hgood', g, ?_⟩
  rw [e3, hg, spanIn_spanIn_of_le hdom.1]
end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint Submodule
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {mt : ℕ} {tΛ : Fin mt → k}

theorem add_mul_pow_of_principal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k)
    (hV : VarietyProperties k) (hlb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint k tΛ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tΛ) {j : ℕ} {F : EquivariantBoundaryVariety k K j}
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tΛ) (hpr0 : ∀ R ∈ F.X, IsPrincipalAt F.π R) {B₁ B₂ a b : IdealSheaf k K} {M : ℕ} (hMp : 0 < M)
    (h₁ : F.IsAdmissibleIdeal F.X B₁) (h₂ : F.IsAdmissibleIdeal F.X B₂) (ha : F.IsAdmissibleIdeal F.X a) (hb : F.IsAdmissibleIdeal F.X b)
    (hrq : F.IsAdmissibleIdeal F.X (idealAdd (idealMul B₁ (idealPow b M)) (idealMul B₂ (idealPow a M)))) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere)
    {R : Subalgebra k K} (hR₁ : R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F B₁) (hR₂ : R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F B₂) (c : w.IsCentredAt R)
    (hpa : IsPrincipalAt (pullback F.X a) R) (hpb : IsPrincipalAt (pullback F.X b) R) (hπ : IsPrincipalAt (pullback F.X F.π) R)
    (P₁ : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F B₁ B₁ w) (P₂ : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F B₂ B₂ w) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F (idealAdd (idealMul B₁ (idealPow b M)) (idealMul B₂ (idealPow a M))) B₁ w ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F (idealAdd (idealMul B₁ (idealPow b M)) (idealMul B₂ (idealPow a M))) B₂ w := by
  set r := idealAdd (idealMul B₁ (idealPow b M)) (idealMul B₂ (idealPow a M)) with hr
  obtain ⟨R₀, ⟨h0, c0⟩, -⟩ := hM.centre (hM.self F).1 hw.1
  have d := below hP F.var hR₁.1 c h0 c0
  have le0 := d.1
  have hXo := isOpenSubspace_self F.var
  obtain ⟨R₁, ⟨hR₁', c₁⟩, -⟩ := hM.centre (hM.isModel_blowup (hM.self F).1 hrq) hw.1
  have pos : ∀ J, F.IsAdmissibleIdeal F.X J → 0 < idealNorm F.X J w := fun J hJ => hM.pos (hM.self F).1 hXo hJ.1 hJ.2.2 hw.1
  obtain ⟨s₁, ⟨j₁, hj₁, ej₁⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var h₁.1 h0 c0
  obtain ⟨s₂, ⟨j₂, hj₂, ej₂⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var h₂.1 h0 c0
  obtain ⟨sa, ⟨xa, hxa, exa⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var ha.1 h0 c0
  obtain ⟨sb, ⟨xb, hxb, exb⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var hb.1 h0 c0
  obtain ⟨-, -, br⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var hrq.1 h0 c0
  have ce : ∃ R' ∈ F.X, w.IsCentredAt R' := ⟨R₀, h0, c0⟩
  have ipa := (hIs.ops ha.1 ha.1).2.2.1 M
  have ipb := (hIs.ops hb.1 hb.1).2.2.1 M
  have nr : idealNorm F.X r w = max (idealNorm F.X B₁ w * idealNorm F.X b w ^ M) (idealNorm F.X B₂ w * idealNorm F.X a w ^ M) := by
    rw [hr, (hP.norm_ops F.var (hIs.ops h₁.1 ipb).1 (hIs.ops h₂.1 ipa).1 ce).2.1,
      (hP.norm_ops F.var h₁.1 ipb ce).1, (hP.norm_ops F.var h₂.1 ipa ce).1,
      (hP.norm_ops F.var hb.1 hb.1 ce).2.2.1 M, (hP.norm_ops F.var ha.1 ha.1 ce).2.2.1 M]
  have vv : ∀ {x y : K} {J J' : IdealSheaf k K}, x ∈ J R₀ → y ∈ J' R₀ → J R₀ ⊆ R₀ → J' R₀ ⊆ R₀ →
      w.v (x * y ^ M) = w.v x * w.v y ^ M := fun hx hy s s' => by
    rw [w.mul _ (c0.1 (s hx)) _ (c0.1 (pow_mem (s' hy) M)), toFun_pow w (c0.1 (s' hy))]
  have m1 : ∀ f ∈ B₁ R₀, f * xb ^ M ∈ r R₀ := fun f hf =>
    subset_span (Or.inl (subset_span ⟨f, hf, xb ^ M, Submodule.pow_mem_pow _ (subset_span hxb) M, rfl⟩))
  have m2 : ∀ f ∈ B₂ R₀, f * xa ^ M ∈ r R₀ := fun f hf =>
    subset_span (Or.inr (subset_span ⟨f, hf, xa ^ M, Submodule.pow_mem_pow _ (subset_span hxa) M, rfl⟩))
  have le : R ≤ R₁ := by
    rcases le_total (idealNorm F.X B₂ w * idealNorm F.X a w ^ M) (idealNorm F.X B₁ w * idealNorm F.X b w ^ M) with n | n
    · have e : w.v (j₁ * xb ^ M) = idealNorm F.X r w := by rw [vv hj₁ hxb s₁ sb, ← ej₁, ← exb, nr, max_eq_left n]
      exact le_of_seminorm_mul_maximal hB hIs hP hN F.var h₁.1 hrq.1 h0 c0 hR₁.1 c hR₁' c₁ hj₁ (pow_mem (sb hxb) M) m1
        (by rw [e]; exact pos r hrq) (fun f hf => by rw [e]; exact br f hf)
    · have e : w.v (j₂ * xa ^ M) = idealNorm F.X r w := by rw [vv hj₂ hxa s₂ sa, ← ej₂, ← exa, nr, max_eq_right n]
      exact (le_of_seminorm_mul_maximal hB hIs hP hN F.var h₂.1 hrq.1 h0 c0 hR₂.1 c hR₁' c₁ hj₂ (pow_mem (sa hxa) M) m2
        (by rw [e]; exact pos r hrq) (fun f hf => by rw [e]; exact br f hf))
  have hl := hP.cen_loc c
  obtain ⟨g₁, g₁0, g₁R, eg₁⟩ := exists_span_eq_span_singleton_of_isPrincipalAt hIs hP hN F.var h₁.1 h0 c0 c d (pos _ h₁) ((hN.var F.var h₁.1).2.2.1 R hR₁.1)
  obtain ⟨g₂, g₂0, g₂R, eg₂⟩ := exists_span_eq_span_singleton_of_isPrincipalAt hIs hP hN F.var h₂.1 h0 c0 c d (pos _ h₂) ((hN.var F.var h₂.1).2.2.1 R hR₂.1)
  obtain ⟨ga, ga0, gaR, ega⟩ := exists_span_eq_span_singleton_of_isPrincipalAt hIs hP hN F.var ha.1 h0 c0 c d (pos _ ha) hpa
  obtain ⟨gb, gb0, gbR, egb⟩ := exists_span_eq_span_singleton_of_isPrincipalAt hIs hP hN F.var hb.1 h0 c0 c d (pos _ hb) hpb
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have mx : g₁ * gb ^ (M' + 1) ∈ boundaryMonoid (pullback F.X F.π) R :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint.mul_mem_boundaryMonoid (mem_boundaryMonoid_of_span_eq_span_singleton hIs h₁.2.2 h0 hl d g₁0 g₁R eg₁) (pow_succ_mem_boundaryMonoid (mem_boundaryMonoid_of_span_eq_span_singleton hIs hb.2.2 h0 hl d gb0 gbR egb) M')
  have my : g₂ * ga ^ (M' + 1) ∈ boundaryMonoid (pullback F.X F.π) R :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint.mul_mem_boundaryMonoid (mem_boundaryMonoid_of_span_eq_span_singleton hIs h₂.2.2 h0 hl d g₂0 g₂R eg₂) (pow_succ_mem_boundaryMonoid (mem_boundaryMonoid_of_span_eq_span_singleton hIs ha.2.2 h0 hl d ga0 gaR ega) M')
  have er : span R (r R₀) = span R {g₁ * gb ^ (M' + 1)} ⊔ span R {g₂ * ga ^ (M' + 1)} := by
    rw [hr, span_idealAdd le0, span_idealMul le0, span_idealMul le0, span_idealPow le0, span_idealPow le0, eg₁, eg₂, ega, egb,
      span_singleton_pow, span_singleton_pow, span_singleton_mul_span_singleton, span_singleton_mul_span_singleton]
  have pr : pullback F.X r R = spanIn R (r R₀) := hIs.pull_at F.var h0 hl d
  have hmono : IsMonomialIdealAt (pullback F.X F.π) (pullback F.X r) R := by
    have hx : g₁ * gb ^ (M' + 1) ∈ pullback F.X r R := by
      rw [pr]; show _ ∈ span R (r R₀); rw [er]; exact mem_sup_left (mem_span_singleton_self _)
    have hy : g₂ * ga ^ (M' + 1) ∈ pullback F.X r R := by
      rw [pr]; show _ ∈ span R (r R₀); rw [er]; exact mem_sup_right (mem_span_singleton_self _)
    apply le_antisymm
    · rw [pr]
      show (span R (r R₀) : Set K) ⊆ (span R (spanIn R (r R₀) ∩ boundaryMonoid (pullback F.X F.π) R) : Set K)
      rw [er]
      refine SetLike.coe_subset_coe.2 (sup_le ?_ ?_) <;> rw [span_singleton_le_iff_mem] <;> apply subset_span
      · exact ⟨pr ▸ hx, mx⟩
      · exact ⟨pr ▸ hy, my⟩
    · rw [pr]
      show (span R (spanIn R (r R₀) ∩ boundaryMonoid (pullback F.X F.π) R) : Set K) ⊆ (span R (r R₀) : Set K)
      exact SetLike.coe_subset_coe.2 (span_le.2 fun x hx => hx.1)
  have gd := isLogRegularPrincipal_of_dominates_of_isMonomialIdealAt hB hIs hV hN hlb hGO hsc hpr0 h₁ hrq.1 h0 hR₁.1 d ⟨hR₁.2, hπ⟩ hmono hR₁' (dominates_of_isCentredAt_of_le c c₁ le)
  exact ⟨isSeenMonomiallyAt_of_le hIs hP hN h₁.1 h0 c0 hR₁ c ⟨hR₁', gd.1⟩ c₁ le P₁,
    isSeenMonomiallyAt_of_le hIs hP hN h₂.1 h0 c0 hR₂ c ⟨hR₁', gd.1⟩ c₁ le P₂⟩
end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint Submodule
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} {t : Fin m → k}

theorem weightedSumModelLocallyEquivalent_of_isLogRegularOfLogBlowupPoint (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k)
    (hV : VarietyProperties k) (hlb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint k t) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k t) [FaithfulSMul k K] {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} (h : BaseGermAxioms V t B T) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F t) : StableModelGluing.WeightedSumModelLocallyEquivalent V t B T := by
  intro i B₁ B₂ α β hB₁ hB₂ hα hβ
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  have q : ∀ {J}, IsStableOnCube V t B T i J → (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J := fun hJ => ⟨hJ.1, hJ.2.1, hJ.2.2.1⟩
  have hπq : IsCoherentIdeal (T.X' i).F.X (pullback (T.X' i).F.X (T.X' i).F.π) := (hM.var (hM.self (T.X' i).F).1).2.2.2.1.1
  obtain ⟨M₁, hM₁⟩ := hIs.pow_le (T.X' i).F.var hB₁.1 hπq hB₁.2.2.1
  obtain ⟨M₂, hM₂⟩ := hIs.pow_le (T.X' i).F.var hB₂.1 hπq hB₂.2.2.1
  set M := max M₁ M₂ + 1 with hMdef
  have Mp : 0 < M := by omega
  have sβ := h.stab_pow i β M hβ
  have sα := h.stab_pow i α M hα
  have s1 := h.stab_mul i _ _ hB₁ sβ
  have s2 := h.stab_mul i _ _ hB₂ sα
  have hr := h.stab_add i _ _ s1 s2
  refine ⟨M, fun w => ?_⟩
  obtain ⟨R₀, ⟨h0, c0⟩, -⟩ := hM.centre (hM.self (T.X' i).F).1 w.2.1
  have ce : ∃ R' ∈ (T.X' i).F.X, w.1.IsCentredAt R' := ⟨R₀, h0, c0⟩
  have pos : ∀ J, IsStableOnCube V t B T i J → 0 < idealNorm (T.X' i).F.X J w.1 := fun J hJ => (h.norm_pos i J hJ w).1
  have er : ∀ S : Subalgebra k (T.Kf i), R₀ ≤ S → span S (idealAdd (idealMul B₁ (idealPow β M)) (idealMul B₂ (idealPow α M)) R₀) =
      span S (B₁ R₀) * span S (β R₀) ^ M ⊔ span S (B₂ R₀) * span S (α R₀) ^ M := fun S hS => by
    rw [span_idealAdd hS, span_idealMul hS, span_idealMul hS, span_idealPow hS, span_idealPow hS]
  refine ⟨?_, ?_, ?_⟩
  · rintro R ⟨hR, c⟩ - hpb hps hPα hPβ hn
    have le0 := (below hP (T.X' i).F.var hR.1 c h0 c0).1
    let s₁ : CubeStableModel V t B T i := ⟨B₁, hB₁⟩
    have P11 := h.ps_idl i s₁ w (h.ps_sub i s₁ α hα w hPα)
    have P1b := (h.ps_mul i s₁ B₁ (idealPow β M) hB₁ sβ w).2 ⟨P11, (h.ps_pow i s₁ β M hβ Mp w).2 hPβ⟩
    have sbp := h.stab_mul i _ _ hβ (h.stab_pi i)
    have hsm : span R (α R₀) ≤ span R (idealMul β (T.X' i).F.π R₀) := by
      refine span_le_of_idealNorm_le hIs hP (q hα).1 (q sbp).1 h0 c0 c le0 ?_ (pos _ sbp) ?_
      · obtain ⟨g, hg⟩ := hps
        rw [hIs.pull_at (T.X' i).F.var h0 (hP.cen_loc c) (below hP (T.X' i).F.var hR.1 c h0 c0)] at hg
        exact ⟨g, by rw [← span_idealAdd le0]; exact SetLike.coe_injective hg⟩
      · rw [(hP.norm_ops (T.X' i).F.var hβ.1 (T.X' i).F.idl ce).1, w.2.2, mul_comm]; exact hn
    exact isSeenMonomiallyAt_both_of_span_eq_sup_mul_pow hB hIs hP hN hM (q hB₁) hB₂.1 (q hβ) (q hr) w.2 h0 c0 hR c (fun R hR => hM₁ M (by omega) R hR)
      hsm hpb er s1.1 P11 P1b
  · rintro R ⟨hR, c⟩ hpa - hps hPα hPβ hn
    have le0 := (below hP (T.X' i).F.var hR.1 c h0 c0).1
    let s₂ : CubeStableModel V t B T i := ⟨B₂, hB₂⟩
    have P22 := h.ps_idl i s₂ w (h.ps_sub i s₂ α hα w hPα)
    have P2a := (h.ps_mul i s₂ B₂ (idealPow α M) hB₂ sα w).2 ⟨P22, (h.ps_pow i s₂ α M hα Mp w).2 hPα⟩
    have sap := h.stab_mul i _ _ hα (h.stab_pi i)
    have hsm : span R (β R₀) ≤ span R (idealMul α (T.X' i).F.π R₀) := by
      refine span_le_of_idealNorm_le hIs hP (q hβ).1 (q sap).1 h0 c0 c le0 ?_ (pos _ sap) ?_
      · obtain ⟨g, hg⟩ := hps
        rw [hIs.pull_at (T.X' i).F.var h0 (hP.cen_loc c) (below hP (T.X' i).F.var hR.1 c h0 c0)] at hg
        exact ⟨g, by rw [sup_comm, ← span_idealAdd le0]; exact SetLike.coe_injective hg⟩
      · rw [(hP.norm_ops (T.X' i).F.var hα.1 (T.X' i).F.idl ce).1, w.2.2, mul_comm]; exact hn
    exact isSeenMonomiallyAt_both_of_span_eq_sup_mul_pow hB hIs hP hN hM (q hB₂) hB₁.1 (q hα) (q hr) w.2 h0 c0 hR c (fun R hR => hM₂ M (by omega) R hR)
      hsm hpa (fun S hS => by rw [er S hS, sup_comm]) s2.1 P22 P2a
  · rintro R ⟨hR₁, c⟩ ⟨hR₂, -⟩ hpa hpb P1α P1β P2α P2β hE
    let s₁ : CubeStableModel V t B T i := ⟨B₁, hB₁⟩
    let s₂ : CubeStableModel V t B T i := ⟨B₂, hB₂⟩
    have P11 := h.ps_idl i s₁ w (h.ps_sub i s₁ α hα w P1α)
    have P22 := h.ps_idl i s₂ w (h.ps_sub i s₂ α hα w P2α)
    have d := below hP (T.X' i).F.var hR₁.1 c h0 c0
    have hπR := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularLocalStatement.principal_pullback_of_dominates hV hIs T i h0 (isLocalSubalgebra_of_isNormalVariety hB (T.X' i).F.var h0) (hP.cen_loc c) d
    obtain ⟨A₁, A₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularLocalStatement.add_mul_pow_of_principal hB hIs hP hN hM hV hlb hGO (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hB hsc (T.X' i))
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hB (fun R hR => (B.snc R hR).2) (T.X' i)) Mp (q hB₁) (q hB₂) (q hα) (q hβ) (q hr) w.2 hR₁ hR₂ c hpa hpb
      hπR P11 P22
    have Q₁ := h.ps_sup i s₁ _ _ s1 s2 w
      ((h.ps_mul i s₁ B₁ (idealPow β M) hB₁ sβ w).2 ⟨P11, (h.ps_pow i s₁ β M hβ Mp w).2 P1β⟩)
      ((h.ps_mul i s₁ B₂ (idealPow α M) hB₂ sα w).2 ⟨hE.1, (h.ps_pow i s₁ α M hα Mp w).2 P1α⟩)
    have Q₂ := h.ps_sup i s₂ _ _ s1 s2 w
      ((h.ps_mul i s₂ B₁ (idealPow β M) hB₁ sβ w).2 ⟨hE.2, (h.ps_pow i s₂ β M hβ Mp w).2 P2β⟩)
      ((h.ps_mul i s₂ B₂ (idealPow α M) hB₂ sα w).2 ⟨P22, (h.ps_pow i s₂ α M hα Mp w).2 P2α⟩)
    exact ⟨⟨A₁, Q₁⟩, ⟨A₂, Q₂⟩⟩
end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

theorem localStatementForAllBases_of_isLogRegularOfLogBlowupPoint (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k)
    (hV : VarietyProperties k) (hlb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint k t) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k t) : LocalStatementForAllBases k p κ red s t φ := by
  intro _ K _ _ _ O _ _ _ V B T h _ hOK
  exact weightedSumModelLocallyEquivalent_of_isLogRegularOfLogBlowupPoint hB hIs hP hN hM hV hlb hGO h hOK.2.1
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularLocalStatement
