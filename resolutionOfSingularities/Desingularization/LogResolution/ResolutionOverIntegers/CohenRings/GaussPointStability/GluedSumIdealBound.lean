import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdealAgreement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GluedSumIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal Set
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isMutuallyBoundedAt_gluedSumIdeal_of_mem_logRegularLocus {m : ℕ} {t : Fin m → Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hN2 : NormalizedBlowupCalculus Λ) (hP : ValuativePointProperties Λ)
    (hM : ModelProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ t) (hLogRegBlowupPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint Λ t) {F : EquivariantBoundaryVariety Λ K 0}
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (B1 B2 : StableModel F) {α β : IdealSheaf Λ K}
    (hα : F.IsAdmissibleIdeal F.X α) (hβ : F.IsAdmissibleIdeal F.X β) {M : ℕ}
    (hr : F.IsAdmissibleIdeal F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) (w : NormSphere F) {R : Subalgebra Λ K}
    (hR1 : R ∈ logRegularLocus F B1.1) (hR2 : R ∈ logRegularLocus F B2.1) (hc : w.1.IsCentredAt R)
    (hJ : IsPrincipalAt (pullback F.X (IdealGluing.gluingIdeal F α β)) R) :
    IdealGluing.IsMutuallyBoundedAt ⟨_, hr⟩ B1 w ∧ IdealGluing.IsMutuallyBoundedAt ⟨_, hr⟩ B2 w := by
  classical
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hR1.1
  have hRX : ∃ R0 ∈ F.X, Dominates R R0 := ⟨R0, hR0, hd⟩
  have hc0 := EmptyNormSphere.isCentredAt_of_dominates hc hd
  have hloc : IsLocalSubalgebra R := hP.cen_loc hc
  have hW1 := NormSphereGermAxioms.isNormalVariety_normalizedBlowup hM F B1
  have hW2 := NormSphereGermAxioms.isNormalVariety_normalizedBlowup hM F B2
  have hπR : pullback F.X F.π R ⊆ R := EmptyNormSphere.pullback_subset (fun R1 h => EmptyNormSphere.subset_of_isCoherentIdeal F.var F.idl h) R
  obtain ⟨g, hg⟩ := hJ
  have hg0 : g ≠ 0 := NormSphereGermAxioms.ne_zero_of_eq_spanIn_singleton hW1 (isAdmissibleIdeal_pullback_normalizedBlowup hM B1 (isAdmissibleIdeal_gluingIdeal hM hα hβ)).1 hR1.1 hg
  have hgs := pullback_eq_spanIn_singleton_iff.1 hg
  simp only [IdealGluing.gluingIdeal, stalkSpan_pullback_idealMul hI F.var hloc hRX, stalkSpan_pullback_idealAdd hI F.var hloc hRX] at hgs
  obtain ⟨a1, ha1, h1⟩ := hB.princ_factor hloc hg0 hgs
  obtain ⟨d1, hd1, h4⟩ := hB.princ_factor hloc ha1 h1
  obtain ⟨e1, he1, h5⟩ := hB.princ_factor hloc ha1 (by rw [mul_comm]; exact h1)
  obtain ⟨g1, hg1⟩ := (hN.var F.var B1.2.1).2.2.1 R hR1.1
  obtain ⟨b1, hb1R0, hb10, hb1⟩ := exists_generator_mem_of_pullback_eq_spanIn hB hI F.var hR0 hloc hd hg1
    (NormSphereGermAxioms.ne_zero_of_eq_spanIn_singleton hW1 (isAdmissibleIdeal_pullback_normalizedBlowup hM B1 B1.2).1 hR1.1 hg1)
  obtain ⟨g2, hg2⟩ := (hN.var F.var B2.2.1).2.2.1 R hR2.1
  obtain ⟨b2, hb2R0, hb20, hb2⟩ := exists_generator_mem_of_pullback_eq_spanIn hB hI F.var hR0 hloc hd hg2
    (NormSphereGermAxioms.ne_zero_of_eq_spanIn_singleton hW2 (isAdmissibleIdeal_pullback_normalizedBlowup hM B2 B2.2).1 hR2.1 hg2)
  obtain ⟨a0, ha0R0, ha00, ha0⟩ := exists_generator_mem_of_pullback_eq_spanIn hB hI F.var hR0 hloc hd (pullback_eq_spanIn_singleton_iff.2 h4) hd1
  obtain ⟨e0, he0R0, he00, he0⟩ := exists_generator_mem_of_pullback_eq_spanIn hB hI F.var hR0 hloc hd (pullback_eq_spanIn_singleton_iff.2 h5) he1
  have hrs : stalkSpan (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) R = Submodule.span R {b1 * e0 ^ M, b2 * a0 ^ M} := by
    simp only [IdealGluing.gluedSumIdeal, stalkSpan_pullback_idealAdd hI F.var hloc hRX, stalkSpan_pullback_idealMul hI F.var hloc hRX, stalkSpan_pullback_idealPow hI F.var hloc hRX]
    rw [pullback_eq_spanIn_singleton_iff.1 hb1, pullback_eq_spanIn_singleton_iff.1 he0, pullback_eq_spanIn_singleton_iff.1 hb2, pullback_eq_spanIn_singleton_iff.1 ha0, span_singleton_pow,
      span_singleton_pow, span_singleton_mul_span_singleton, span_singleton_mul_span_singleton, Set.insert_eq, Submodule.span_union]
  have hrR : pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) R = spanIn R {b1 * e0 ^ M, b2 * a0 ^ M} := by
    rw [← coe_stalkSpan_pullback, hrs]; rfl
  have hm1 : b1 * e0 ^ M ∈ boundaryMonoid (pullback F.X F.π) R := NormSphereGermAxioms.mul_mem_boundaryMonoid
    (mem_boundaryMonoid_of_eq_spanIn_singleton (EmptyNormSphere.pullback_subset (NormSphereGermAxioms.subset_of_isAdmissibleIdeal B1.2) R (by rw [hb1]; exact Submodule.subset_span rfl)) hb10 hb1
      ((isAdmissibleIdeal_pullback_normalizedBlowup hM B1 B1.2).2.2 R hR1.1))
    (pow_mem_boundaryMonoid hπR (mem_boundaryMonoid_of_eq_spanIn_singleton (EmptyNormSphere.pullback_subset (NormSphereGermAxioms.subset_of_isAdmissibleIdeal hβ) R (by rw [he0]; exact Submodule.subset_span rfl))
      he00 he0 ((isAdmissibleIdeal_pullback_normalizedBlowup hM B1 hβ).2.2 R hR1.1)) M)
  have hm2 : b2 * a0 ^ M ∈ boundaryMonoid (pullback F.X F.π) R := NormSphereGermAxioms.mul_mem_boundaryMonoid
    (mem_boundaryMonoid_of_eq_spanIn_singleton (EmptyNormSphere.pullback_subset (NormSphereGermAxioms.subset_of_isAdmissibleIdeal B2.2) R (by rw [hb2]; exact Submodule.subset_span rfl)) hb20 hb2
      ((isAdmissibleIdeal_pullback_normalizedBlowup hM B2 B2.2).2.2 R hR2.1))
    (pow_mem_boundaryMonoid hπR (mem_boundaryMonoid_of_eq_spanIn_singleton (EmptyNormSphere.pullback_subset (NormSphereGermAxioms.subset_of_isAdmissibleIdeal hα) R (by rw [ha0]; exact Submodule.subset_span rfl))
      ha00 ha0 ((isAdmissibleIdeal_pullback_normalizedBlowup hM B1 hα).2.2 R hR1.1)) M)
  have hps : ∀ s : StableModel F, R ∈ logRegularLocus F s.1 → IsMonomiallyBoundedAt s (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) w := by
    intro s hs
    refine ⟨R, hs, hc, {b1 * e0 ^ M, b2 * a0 ^ M}, ?_, ?_, ?_⟩
    · intro m hm
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      exacts [hm1, hm2]
    · rw [hrR]; simp
    · intro m hm
      refine EmptyNormSphere.toFun_le_idealNorm_of_mem_pullback F (NormSphereGermAxioms.subset_of_isAdmissibleIdeal hr) hc ?_
      rw [hrR]; refine Submodule.subset_span ?_
      simpa using hm
  have hmod3 : F.IsBlowupModel (normalizedBlowup (normalizedBlowup F.X B1.1) (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M))) :=
    hM.isModel_blowup (NormSphereGermAxioms.isBlowupModel_normalizedBlowup F B1) (isAdmissibleIdeal_pullback_normalizedBlowup hM B1 hr)
  have hW3 := (hM.var hmod3).1
  have hIr1 := (isAdmissibleIdeal_pullback_normalizedBlowup hM B1 hr).1
  have hWr : IsNormalVariety (normalizedBlowup F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) := NormSphereGermAxioms.isNormalVariety_normalizedBlowup hM F ⟨_, hr⟩
  obtain ⟨Sx, ⟨hSx, hcSx⟩, -⟩ := hM.centre hmod3 w.2.1
  have hlocSx := hP.cen_loc hcSx
  have hSxR : Dominates Sx R := by
    obtain ⟨R', hR', hd'⟩ := (hN.var hW1 hIr1).2.1.1 Sx hSx
    obtain rfl := hP.cen_uniq hW1 hR' hR1.1 (EmptyNormSphere.isCentredAt_of_dominates hcSx hd') hc
    exact hd'
  obtain ⟨s, hsT, hs0, hSs⟩ := (hN.at_pt hW1 hIr1 hR1.1 hrR).1 ⟨hSx, hSxR.1⟩
  have hgoodSx : IsLogRegular (pullback F.X F.π) Sx := by
    obtain ⟨A, hA, hRA, hAsub⟩ := ((hGO K 0 F hsc _ (NormSphereGermAxioms.isBlowupModel_normalizedBlowup F B1)).1
      (fun R' hR' _ => Or.inl (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_pullback_eq_spanIn_singleton hM hP hπ (NormSphereGermAxioms.isBlowupModel_normalizedBlowup F B1) hR'))).2 R ⟨hR1.1, hR1.2⟩
    have hAW : spec A ⊆ normalizedBlowup F.X B1.1 := fun R' h => (hAsub h).1
    obtain ⟨T0, hT0f, hT0A, -, hT0⟩ := (hM.var (NormSphereGermAxioms.isBlowupModel_normalizedBlowup F B1)).2.2.2.1.1 A hA hAW
    let C : LogCoordinates R (pullback F.X F.π R) := hR1.2.some
    have hex : ∀ t : K, ∃ a : Fin C.r → ℤ, t ∈ ({b1 * e0 ^ M, b2 * a0 ^ M} : Set K) →
        a ∈ C.Q ∧ IsUnitIn R (t / LocalToricChart.monomial C.e a) := by
      intro t
      by_cases ht : t ∈ ({b1 * e0 ^ M, b2 * a0 ^ M} : Set K)
      · have htm : t ∈ boundaryMonoid (pullback F.X F.π) R := by rcases ht with rfl | rfl; exacts [hm1, hm2]
        obtain ⟨a, ha, hu⟩ := LocalToricChart.exists_isUnitIn_div_monomial C htm
        exact ⟨a, fun _ => ⟨ha, hu⟩⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose a ha using hex
    let gg : ℕ → K := fun i => if i = 0 then s else if i = 1 then b1 * e0 ^ M else b2 * a0 ^ M
    have hgT : ∀ i, gg i ∈ ({b1 * e0 ^ M, b2 * a0 ^ M} : Set K) := by
      intro i; simp only [gg]; split_ifs
      exacts [hsT, Or.inl rfl, Or.inr rfl]
    have hTg : ∀ t ∈ ({b1 * e0 ^ M, b2 * a0 ^ M} : Set K), ∃ i ∈ Set.Iic 2, gg i = t := by
      rintro t (rfl | rfl)
      · exact ⟨1, by simp, by simp [gg]⟩
      · exact ⟨2, by simp, by simp [gg]⟩
    have hblc := ToricChart.CubeMonoid.ToricChartGenerization.NormalizedBlowupChart.normalizedBlowupChart_eq C.e a hsT (fun t ht => (ha t ht).2) gg 2 (by simp [gg]) hgT hTg
    rw [hblc] at hSs
    have hπS : pullback F.X F.π Sx ⊆ spanIn Sx (pullback F.X F.π R) := by
      rw [hI.pull_at F.var hR0 hlocSx (dominates_trans hSxR hd)]
      exact NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl (fun x hx => Submodule.subset_span (NormSphereGermAxioms.mem_pullback_of_dominates hR0 hd hx))
    exact hLogRegBlowupPoint K (pullback F.X F.π) A R Sx F.p F.p_prime F.p_nonunit hA hRA ⟨T0, hT0f, hT0A, hT0⟩
      (fun R' h => by
        obtain ⟨R1, hR1X, -, -, -, -, -, -, hd1⟩ := (hAsub h).1
        exact NormSphereGermAxioms.mem_pullback_of_dominates hR1X hd1 (F.pπ R1 hR1X))
      (fun R' h i => by
        obtain ⟨R1, hR1X, -, -, -, -, -, -, hd1⟩ := (hAsub h).1
        exact NormSphereGermAxioms.mem_pullback_of_dominates hR1X hd1 (hsc R1 hR1X i))
      (fun R' h => (hAsub h).2) (isChartPoint_of_mem hV hW3 hSx) (fun f hf => pullback_subset_of_dominates hSxR hf) hπS
      (NormSphereGermAxioms.exists_pullback_boundaryIdeal_eq_spanIn hP F hπ B1 hR1.1 hc) C (fun i => a (gg i)) 2 (fun i => (ha (gg i) (hgT i)).1) hSs
  have hprSx : pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) Sx = spanIn Sx {s} := by
    rw [pullback_eq_spanIn_of_dominates hI F.var hR0 hloc hlocSx hd hSxR hrR]
    refine spanIn_eq_spanIn_singleton_of_div_mem hsT (fun t ht => ?_) hs0
    exact ((hB.spec_iff.1 hSs).2.1) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal.mem_normalization (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)))
  have H : ∀ S' ∈ normalizedBlowup F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M), w.1.IsCentredAt S' → Dominates Sx S' →
      ∃ R3 ∈ normalizedBlowup (normalizedBlowup F.X B1.1) (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)), Dominates S' R3 := by
    intro S' hS' hcS' hSxS'
    have hlocS' := hP.cen_loc hcS'
    have hS'X : ∃ R1 ∈ F.X, Dominates S' R1 := by
      obtain ⟨R1, hR1X, -, -, -, -, -, -, hd1⟩ := hS'; exact ⟨R1, hR1X, hd1⟩
    have hdS' : Dominates S' R0 := dominates_of_isCentredAt hP F.var hR0 hc0 hcS' hS'X
    obtain ⟨gS, hgS⟩ := (hN.var F.var hr.1).2.2.1 S' hS'
    have hgS0 := NormSphereGermAxioms.ne_zero_of_eq_spanIn_singleton hWr (isAdmissibleIdeal_pullback_normalizedBlowup hM ⟨_, hr⟩ hr).1 hS' hgS
    have hsub1 : pullback F.X (idealMul B1.1 (idealPow β M)) S' ⊆ pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) S' :=
      NormSphereGermAxioms.pullback_subset_pullback (fun R1 _ x hx => Submodule.subset_span
        (show x ∈ IdealGluing.gluedSumIdeal B1.1 B2.1 α β M R1 from Submodule.subset_span (Or.inl hx))) S'
    have hsub2 : pullback F.X (idealMul B2.1 (idealPow α M)) S' ⊆ pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) S' :=
      NormSphereGermAxioms.pullback_subset_pullback (fun R1 _ x hx => Submodule.subset_span
        (show x ∈ IdealGluing.gluedSumIdeal B1.1 B2.1 α β M R1 from Submodule.subset_span (Or.inr hx))) S'
    have hb1S : b1 ∈ pullback F.X B1.1 S' := NormSphereGermAxioms.mem_pullback_of_dominates hR0 hdS' hb1R0
    have hb2S : b2 ∈ pullback F.X B2.1 S' := NormSphereGermAxioms.mem_pullback_of_dominates hR0 hdS' hb2R0
    have he0S : e0 ∈ pullback F.X β S' := NormSphereGermAxioms.mem_pullback_of_dominates hR0 hdS' he0R0
    have ha0S : a0 ∈ pullback F.X α S' := NormSphereGermAxioms.mem_pullback_of_dominates hR0 hdS' ha0R0
    have hmem1 : ∀ x ∈ stalkSpan (pullback F.X B1.1) S', x * e0 ^ M ∈ stalkSpan (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) S' := by
      intro x hx
      have : x * e0 ^ M ∈ stalkSpan (pullback F.X (idealMul B1.1 (idealPow β M))) S' := by
        rw [stalkSpan_pullback_idealMul hI F.var hlocS' hS'X, stalkSpan_pullback_idealPow hI F.var hlocS' hS'X]
        exact Submodule.mul_mem_mul hx (Submodule.pow_mem_pow _ (Submodule.subset_span he0S) M)
      exact (stalkSpan_pullback_le_iff.2 hsub1) this
    have hmem2 : ∀ x ∈ stalkSpan (pullback F.X B2.1) S', x * a0 ^ M ∈ stalkSpan (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) S' := by
      intro x hx
      have : x * a0 ^ M ∈ stalkSpan (pullback F.X (idealMul B2.1 (idealPow α M))) S' := by
        rw [stalkSpan_pullback_idealMul hI F.var hlocS' hS'X, stalkSpan_pullback_idealPow hI F.var hlocS' hS'X]
        exact Submodule.mul_mem_mul hx (Submodule.pow_mem_pow _ (Submodule.subset_span ha0S) M)
      exact (stalkSpan_pullback_le_iff.2 hsub2) this
    have hsS : s ∈ stalkSpan (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) S' := by
      rcases hsT with rfl | rfl
      exacts [hmem1 b1 (Submodule.subset_span hb1S), hmem2 b2 (Submodule.subset_span hb2S)]
    have hrS' : stalkSpan (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) S' = Submodule.span S' {s} :=
      eq_span_singleton_of_dominates hSxS' (pullback_eq_spanIn_singleton_iff.1 hgS) hgS0 hsS (fun x hx => by
        have hx' : x ∈ pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) S' := by rw [← coe_stalkSpan_pullback]; exact hx
        rw [← hprSx]; exact pullback_subset_of_dominates hSxS' hx')
    have hS'R : Dominates S' R := by
      rcases hsT with rfl | rfl
      · have hBS := eq_span_singleton_of_mul_mem (N := stalkSpan (pullback F.X B1.1) S') (Submodule.subset_span hb1S) (pow_ne_zero _ he00) (fun x hx => by
          rw [spanIn_eq_span, ← hrS']; exact hmem1 x hx)
        obtain ⟨R2, hR2', hS'R2⟩ := exists_mem_normalizedBlowup_dominates_of_isPrincipalAt hN2 F.var B1.2.1 (isChartPoint_of_mem hV hWr hS') ⟨R0, hR0, hdS'⟩
          ⟨b1, pullback_eq_spanIn_singleton_iff.2 hBS⟩
        obtain rfl := hP.cen_uniq hW1 hR2' hR1.1 (EmptyNormSphere.isCentredAt_of_dominates hcS' hS'R2) hc
        exact hS'R2
      · have hBS := eq_span_singleton_of_mul_mem (N := stalkSpan (pullback F.X B2.1) S') (Submodule.subset_span hb2S) (pow_ne_zero _ ha00) (fun x hx => by
          rw [spanIn_eq_span, ← hrS']; exact hmem2 x hx)
        obtain ⟨R2, hR2', hS'R2⟩ := exists_mem_normalizedBlowup_dominates_of_isPrincipalAt hN2 F.var B2.2.1 (isChartPoint_of_mem hV hWr hS') ⟨R0, hR0, hdS'⟩
          ⟨b2, pullback_eq_spanIn_singleton_iff.2 hBS⟩
        obtain rfl := hP.cen_uniq hW2 hR2' hR2.1 (EmptyNormSphere.isCentredAt_of_dominates hcS' hS'R2) hc
        exact hS'R2
    exact exists_mem_normalizedBlowup_dominates_of_isPrincipalAt hN2 hW1 hIr1 (isChartPoint_of_mem hV hWr hS') ⟨R, hR1.1, hS'R⟩
      ⟨gS, by rw [hI.pull_pull F.var hW1 (hN.var F.var B1.2.1).2.1.1 hlocS' ⟨R, hR1.1, hS'R⟩]; exact hgS⟩
  have hSxr : Sx ∈ normalizedBlowup F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) :=
    mem_normalizedBlowup_of_isPrincipalAt hN2 hP F.var hr.1 hW3 hSx (isChartPoint_of_mem hV hW3 hSx) hcSx ⟨R0, hR0, dominates_trans hSxR hd⟩ ⟨s, hprSx⟩ H
  have hb1x := pullback_eq_spanIn_of_dominates hI F.var hR0 hloc hlocSx hd hSxR hb1
  have hb2x := pullback_eq_spanIn_of_dominates hI F.var hR0 hloc hlocSx hd hSxR hb2
  refine ⟨⟨?_, hps B1 hR1⟩, ⟨?_, hps B2 hR2⟩⟩
  · refine EmptyNormSphere.isMonomiallyBoundedAt_of_pullback_eq_spanIn F ⟨_, hr⟩ B1.1 (NormSphereGermAxioms.subset_of_isAdmissibleIdeal B1.2) w ⟨hSxr, hgoodSx⟩ hcSx hb1x hb10
      (fun x hx => NormSphereGermAxioms.radicalIn_spanIn_singleton_subset ?_)
    have := (isAdmissibleIdeal_pullback_normalizedBlowup hM ⟨_, hr⟩ B1.2).2.2 Sx hSxr hx
    rwa [hb1x] at this
  · refine EmptyNormSphere.isMonomiallyBoundedAt_of_pullback_eq_spanIn F ⟨_, hr⟩ B2.1 (NormSphereGermAxioms.subset_of_isAdmissibleIdeal B2.2) w ⟨hSxr, hgoodSx⟩ hcSx hb2x hb20
      (fun x hx => NormSphereGermAxioms.radicalIn_spanIn_singleton_subset ?_)
    have := (isAdmissibleIdeal_pullback_normalizedBlowup hM ⟨_, hr⟩ B2.2).2.2 Sx hSxr hx
    rwa [hb2x] at this

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GluedSumIdeal
