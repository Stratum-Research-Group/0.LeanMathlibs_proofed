import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StalkSpanPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isAdmissibleIdeal_gluingIdeal (hM : ModelProperties Λ) {F : EquivariantBoundaryVariety Λ K 0} {α β : IdealSheaf Λ K} (hα : F.IsAdmissibleIdeal F.X α) (hβ : F.IsAdmissibleIdeal F.X β) :
    F.IsAdmissibleIdeal F.X (IdealGluing.gluingIdeal F α β) := by
  have hπ : F.IsAdmissibleIdeal F.X F.π := LevelModels.isAdmissibleIdeal_boundaryIdeal hM
  unfold IdealGluing.gluingIdeal
  exact (LevelModels.isAdmissibleIdeal_mul_add_pow hM (LevelModels.isAdmissibleIdeal_mul_add_pow hM hα hβ).1 (LevelModels.isAdmissibleIdeal_mul_add_pow hM
    (LevelModels.isAdmissibleIdeal_mul_add_pow hM hα (LevelModels.isAdmissibleIdeal_mul_add_pow hM hβ hπ).1).2.1 (LevelModels.isAdmissibleIdeal_mul_add_pow hM (LevelModels.isAdmissibleIdeal_mul_add_pow hM hα hπ).1 hβ).2.1).1).1

theorem isAdmissibleIdeal_gluedSumIdeal (hM : ModelProperties Λ) {F : EquivariantBoundaryVariety Λ K 0} (B1 B2 : StableModel F) {α β : IdealSheaf Λ K} (hα : F.IsAdmissibleIdeal F.X α)
    (hβ : F.IsAdmissibleIdeal F.X β) (M : ℕ) : F.IsAdmissibleIdeal F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) := by
  unfold IdealGluing.gluedSumIdeal
  exact (LevelModels.isAdmissibleIdeal_mul_add_pow hM (LevelModels.isAdmissibleIdeal_mul_add_pow hM B1.2 ((LevelModels.isAdmissibleIdeal_mul_add_pow hM hβ hβ).2.2 M)).1
    (LevelModels.isAdmissibleIdeal_mul_add_pow hM B2.2 ((LevelModels.isAdmissibleIdeal_mul_add_pow hM hα hα).2.2 M)).1).2.1

theorem isAdmissibleIdeal_pullback_normalizedBlowup (hM : ModelProperties Λ) {F : EquivariantBoundaryVariety Λ K 0} (s : StableModel F) {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal (normalizedBlowup F.X s.1) (pullback F.X J) :=
  hM.pullbackIdealQuasiCoherent K 0 F _ _ J (NormSphereGermAxioms.isBlowupModel_normalizedBlowup F s) (NormSphereGermAxioms.isOpenSubspace_self (NormSphereGermAxioms.isNormalVariety_normalizedBlowup hM F s)) hJ

theorem isMutuallyBoundedAt_gluedSumIdeal_of_idealNorm_lt (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hN2 : NormalizedBlowupCalculus Λ) (hP : ValuativePointProperties Λ)
    (hM : ModelProperties Λ) {F : EquivariantBoundaryVariety Λ K 0} (B1 B2 : StableModel F) {α β : IdealSheaf Λ K}
    (hα : F.IsAdmissibleIdeal F.X α) (hβ : F.IsAdmissibleIdeal F.X β) {M : ℕ} (hM1 : ∀ R ∈ F.X, idealPow F.π M R ⊆ B1.1 R)
    (hr : F.IsAdmissibleIdeal F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) (w : NormSphere F) {R : Subalgebra Λ K}
    (hR : R ∈ logRegularLocus F B1.1) (hc : w.1.IsCentredAt R) (hJ : IsPrincipalAt (pullback F.X (IdealGluing.gluingIdeal F α β)) R)
    (hlt : idealNorm F.X α w.1 < idealNorm F.X (idealMul β F.π) w.1) :
    IdealGluing.IsMutuallyBoundedAt ⟨_, hr⟩ B1 w := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hR.1
  have hRX : ∃ R0 ∈ F.X, Dominates R R0 := ⟨R0, hR0, hd⟩
  have hc0 := EmptyNormSphere.isCentredAt_of_dominates hc hd
  have hloc : IsLocalSubalgebra R := hP.cen_loc hc
  have hW1 := NormSphereGermAxioms.isNormalVariety_normalizedBlowup hM F B1
  obtain ⟨g, hg⟩ := hJ
  have hg0 : g ≠ 0 := NormSphereGermAxioms.ne_zero_of_eq_spanIn_singleton hW1 (isAdmissibleIdeal_pullback_normalizedBlowup hM B1 (isAdmissibleIdeal_gluingIdeal hM hα hβ)).1 hR.1 hg
  have hgs := pullback_eq_spanIn_singleton_iff.1 hg
  simp only [IdealGluing.gluingIdeal, stalkSpan_pullback_idealMul hI F.var hloc hRX, stalkSpan_pullback_idealAdd hI F.var hloc hRX] at hgs
  obtain ⟨a1, ha1, h1⟩ := hB.princ_factor hloc hg0 hgs
  obtain ⟨q1, hq1, h2⟩ := hB.princ_factor hloc hg0 (by rw [mul_comm]; exact hgs)
  obtain ⟨c1, hc1, h3⟩ := hB.princ_factor hloc hq1 h2
  obtain ⟨e1, he1, h4⟩ := hB.princ_factor hloc ha1 (by rw [mul_comm]; exact h1)
  have hle : stalkSpan (pullback F.X α) R ≤ stalkSpan (pullback F.X β) R * stalkSpan (pullback F.X F.π) R := by
    rcases le_or_le_of_sup_eq_span_singleton hB hloc _ _ h3 hc1 with h | h
    · exfalso
      have : idealNorm F.X (idealMul β F.π) w.1 ≤ idealNorm F.X α w.1 := by
        refine idealNorm_le_of_pullback_subset hP F (NormSphereGermAxioms.subset_of_isAdmissibleIdeal hα) hc hRX ?_
        rw [← stalkSpan_pullback_le_iff, stalkSpan_pullback_idealMul hI F.var hloc hRX]; exact h
      linarith
    · exact h
  obtain ⟨g1, hg1⟩ := (hN.var F.var B1.2.1).2.2.1 R hR.1
  have hg10 := NormSphereGermAxioms.ne_zero_of_eq_spanIn_singleton hW1 (isAdmissibleIdeal_pullback_normalizedBlowup hM B1 B1.2).1 hR.1 hg1
  obtain ⟨b1, hb1R0, hb10, hb1⟩ := exists_generator_mem_of_pullback_eq_spanIn hB hI F.var hR0 hloc hd hg1 hg10
  obtain ⟨b0, hb0R0, hb00, hb0⟩ := exists_generator_mem_of_pullback_eq_spanIn hB hI F.var hR0 hloc hd (pullback_eq_spanIn_singleton_iff.2 h4) he1
  have hf10 : b1 * b0 ^ M ≠ 0 := mul_ne_zero hb10 (pow_ne_zero _ hb00)
  have hpiM : stalkSpan (pullback F.X F.π) R ^ M ≤ stalkSpan (pullback F.X B1.1) R := by
    rw [← stalkSpan_pullback_idealPow hI F.var hloc hRX, stalkSpan_pullback_le_iff]
    exact NormSphereGermAxioms.pullback_subset_pullback (fun R1 hR1 x hx => Submodule.subset_span (hM1 R1 hR1 hx)) R
  have hB2le := stalkSpan_pullback_le_one (X := F.X) (NormSphereGermAxioms.subset_of_isAdmissibleIdeal B2.2) R
  have hrR : stalkSpan (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) R = Submodule.span R {b1 * b0 ^ M} := by
    simp only [IdealGluing.gluedSumIdeal, stalkSpan_pullback_idealAdd hI F.var hloc hRX, stalkSpan_pullback_idealMul hI F.var hloc hRX, stalkSpan_pullback_idealPow hI F.var hloc hRX]
    rw [sup_eq_left.2 ?_]
    · rw [pullback_eq_spanIn_singleton_iff.1 hb1, pullback_eq_spanIn_singleton_iff.1 hb0, span_singleton_pow, span_singleton_mul_span_singleton]
    · refine le_trans (mul_le_mul' hB2le (pow_le_pow_of_le hle M)) ?_
      rw [one_mul, mul_pow, mul_comm (stalkSpan (pullback F.X B1.1) R)]
      exact mul_le_mul' le_rfl hpiM
  have hrp : pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) R = spanIn R {b1 * b0 ^ M} := pullback_eq_spanIn_singleton_iff.2 hrR
  have hWr : IsNormalVariety (normalizedBlowup F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) := NormSphereGermAxioms.isNormalVariety_normalizedBlowup hM F ⟨_, hr⟩
  have H : ∀ S ∈ normalizedBlowup F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M), w.1.IsCentredAt S → Dominates R S →
      ∃ R2 ∈ normalizedBlowup F.X B1.1, Dominates S R2 := by
    intro S hS hcS hRS
    have hlocS := hP.cen_loc hcS
    have hSX : ∃ R1 ∈ F.X, Dominates S R1 := by
      obtain ⟨R1, hR1, -, -, -, -, -, -, hd1⟩ := hS; exact ⟨R1, hR1, hd1⟩
    have hdS : Dominates S R0 := dominates_of_isCentredAt hP F.var hR0 hc0 hcS hSX
    obtain ⟨gS, hgS⟩ := (hN.var F.var hr.1).2.2.1 S hS
    have hgS0 := NormSphereGermAxioms.ne_zero_of_eq_spanIn_singleton hWr (isAdmissibleIdeal_pullback_normalizedBlowup hM ⟨_, hr⟩ hr).1 hS hgS
    have hsub1 : pullback F.X (idealMul B1.1 (idealPow β M)) S ⊆ pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) S :=
      NormSphereGermAxioms.pullback_subset_pullback (fun R1 _ x hx => Submodule.subset_span
        (show x ∈ IdealGluing.gluedSumIdeal B1.1 B2.1 α β M R1 from Submodule.subset_span (Or.inl hx))) S
    have hb1S : b1 ∈ pullback F.X B1.1 S := NormSphereGermAxioms.mem_pullback_of_dominates hR0 hdS hb1R0
    have hb0S : b0 ∈ pullback F.X β S := NormSphereGermAxioms.mem_pullback_of_dominates hR0 hdS hb0R0
    have hmemS : ∀ x ∈ stalkSpan (pullback F.X B1.1) S, x * b0 ^ M ∈ stalkSpan (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) S := by
      intro x hx
      have : x * b0 ^ M ∈ stalkSpan (pullback F.X (idealMul B1.1 (idealPow β M))) S := by
        rw [stalkSpan_pullback_idealMul hI F.var hlocS hSX, stalkSpan_pullback_idealPow hI F.var hlocS hSX]
        exact Submodule.mul_mem_mul hx (Submodule.pow_mem_pow _ (Submodule.subset_span hb0S) M)
      exact (stalkSpan_pullback_le_iff.2 hsub1) this
    have hrS : stalkSpan (pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M)) S = Submodule.span S {b1 * b0 ^ M} :=
      eq_span_singleton_of_dominates hRS (pullback_eq_spanIn_singleton_iff.1 hgS) hgS0 (hmemS b1 (Submodule.subset_span hb1S)) (fun x hx => by
        have hx' : x ∈ pullback F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) S := by rw [← coe_stalkSpan_pullback]; exact hx
        rw [← hrp]; exact pullback_subset_of_dominates hRS hx')
    have hB1S : stalkSpan (pullback F.X B1.1) S = Submodule.span S {b1} :=
      eq_span_singleton_of_mul_mem (Submodule.subset_span hb1S) (pow_ne_zero _ hb00) (fun x hx => by
        rw [spanIn_eq_span, ← hrS]; exact hmemS x hx)
    exact exists_mem_normalizedBlowup_dominates_of_isPrincipalAt hN2 F.var B1.2.1 (isChartPoint_of_mem hV hWr hS) ⟨R0, hR0, hdS⟩ ⟨b1, pullback_eq_spanIn_singleton_iff.2 hB1S⟩
  have hRr : R ∈ normalizedBlowup F.X (IdealGluing.gluedSumIdeal B1.1 B2.1 α β M) :=
    mem_normalizedBlowup_of_isPrincipalAt hN2 hP F.var hr.1 hW1 hR.1 (isChartPoint_of_mem hV hW1 hR.1) hc hRX ⟨_, hrp⟩ H
  refine ⟨?_, ?_⟩
  · refine EmptyNormSphere.isMonomiallyBoundedAt_of_pullback_eq_spanIn F ⟨_, hr⟩ B1.1 (NormSphereGermAxioms.subset_of_isAdmissibleIdeal B1.2) w ⟨hRr, hR.2⟩ hc hb1 hb10
      (fun x hx => NormSphereGermAxioms.radicalIn_spanIn_singleton_subset ?_)
    have := (isAdmissibleIdeal_pullback_normalizedBlowup hM ⟨_, hr⟩ B1.2).2.2 R hRr hx
    rwa [hb1] at this
  · refine EmptyNormSphere.isMonomiallyBoundedAt_of_pullback_eq_spanIn F B1 _ (NormSphereGermAxioms.subset_of_isAdmissibleIdeal hr) w hR hc hrp hf10 (fun x hx => NormSphereGermAxioms.radicalIn_spanIn_singleton_subset ?_)
    have := (isAdmissibleIdeal_pullback_normalizedBlowup hM B1 hr).2.2 R hR.1 hx
    rwa [hrp] at this

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
