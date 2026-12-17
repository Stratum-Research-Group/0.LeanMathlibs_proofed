import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereTopology
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
open Classical
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem spanIn_subset_spanIn_of_le {R0 R : Subalgebra Λ K} (h : R0 ≤ R) {S T : Set K} (hST : S ⊆ spanIn R T) :
    spanIn R0 S ⊆ spanIn R T := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hST hy
  | zero => exact Submodule.zero_mem (Submodule.span R T)
  | add y z _ _ hy hz => exact Submodule.add_mem (Submodule.span R T) hy hz
  | smul r y _ hy =>
    have := Submodule.smul_mem (Submodule.span R T) (⟨r, h r.2⟩ : R) hy
    rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢
    exact this

theorem mem_pullback_of_dominates {X : PointSpace Λ K} {J : IdealSheaf Λ K} {R R0 : Subalgebra Λ K} (hR0 : R0 ∈ X) (hd : Dominates R R0)
    {f : K} (hf : f ∈ J R0) : f ∈ pullback X J R :=
  Submodule.subset_span ⟨R0, hR0, hd, hf⟩

theorem pullback_subset_pullback {X : PointSpace Λ K} {J1 J2 : IdealSheaf Λ K} (h : ∀ R0 ∈ X, J1 R0 ⊆ spanIn R0 (J2 R0))
    (R : Subalgebra Λ K) : pullback X J1 R ⊆ pullback X J2 R := by
  refine spanIn_subset_spanIn_of_le le_rfl ?_
  rintro f ⟨R0, hR0, hd, hf⟩
  exact spanIn_subset_spanIn_of_le hd.1 (fun g hg => mem_pullback_of_dominates hR0 hd hg) (h R0 hR0 hf)

theorem idealNorm_le_of_subset_spanIn {W : PointSpace Λ K} {J1 J2 : IdealSheaf Λ K} (h2 : ∀ R ∈ W, J2 R ⊆ R)
    (h : ∀ R ∈ W, J1 R ⊆ spanIn R (J2 R)) (w : LocalSeminorm Λ K) : idealNorm W J1 w ≤ idealNorm W J2 w := by
  refine Real.sSup_le (fun t ht => ?_) (EmptyNormSphere.idealNorm_nonneg W J2 w)
  obtain ⟨R, hR, hc, f, hf, rfl⟩ := ht
  exact (EmptyNormSphere.toFun_le_and_mem_of_mem_spanIn hc (h2 R hR) (EmptyNormSphere.idealNorm_nonneg W J2 w)
    (fun g hg => EmptyNormSphere.toFun_le_idealNorm h2 hR hc hg) (h R hR hf)).1

theorem exists_mem_ne_zero_of_isCoherentIdeal {W : PointSpace Λ K} {J : IdealSheaf Λ K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) {R : Subalgebra Λ K}
    (hR : R ∈ W) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨A, hA, hRA, hAW⟩ := (isOpenSubspace_self hW).2 R hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A hA hAW
  exact ⟨f, by rw [hJS R hRA]; exact Submodule.subset_span hfS, hf0⟩

theorem ne_zero_of_eq_spanIn_singleton {W : PointSpace Λ K} {J : IdealSheaf Λ K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) {R : Subalgebra Λ K}
    (hR : R ∈ W) {g : K} (hg : J R = spanIn R {g}) : g ≠ 0 := by
  rintro rfl
  obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isCoherentIdeal hW hJ hR
  rw [hg] at hf
  unfold spanIn at hf
  rw [Submodule.span_zero_singleton] at hf
  exact hf0 ((Submodule.mem_bot _).1 hf)

theorem radicalIn_spanIn_singleton_subset {R : Subalgebra Λ K} {g : K} : radicalIn R (spanIn R {g}) ⊆ radicalIn R {g} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  unfold spanIn at hn ⊢
  rwa [Submodule.span_span] at hn

theorem mul_mem_boundaryMonoid {π : IdealSheaf Λ K} {R : Subalgebra Λ K} {m m' : K} (hm : m ∈ boundaryMonoid π R) (hm' : m' ∈ boundaryMonoid π R) :
    m * m' ∈ boundaryMonoid π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  obtain ⟨-, k, hk⟩ := hm'.2.2 hf
  refine ⟨hfR, n + k, ?_⟩
  rw [pow_add]
  have := Submodule.mul_mem_mul (M := Submodule.span R ({m} : Set K)) (N := Submodule.span R ({m'} : Set K)) hn hk
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton] at this
  exact this

variable [FaithfulSMul Λ K]

theorem isBlowupModel_normalizedBlowup (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) : F.IsBlowupModel (normalizedBlowup F.X s.1) := ⟨s.1, s.2, rfl⟩

theorem isNormalVariety_normalizedBlowup (hM : ModelProperties Λ) (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) : IsNormalVariety (normalizedBlowup F.X s.1) :=
  (hM.var (isBlowupModel_normalizedBlowup F s)).1

theorem eq_of_isCentredAt_of_mem_logRegularLocus (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) {F : EquivariantBoundaryVariety Λ K 0} (s : StableModel F) {w : LocalSeminorm Λ K}
    {R R' : Subalgebra Λ K} (hR : R ∈ logRegularLocus F s.1) (hR' : R' ∈ logRegularLocus F s.1) (hc : w.IsCentredAt R)
    (hc' : w.IsCentredAt R') : R = R' :=
  hP.cen_uniq (isNormalVariety_normalizedBlowup hM F s) hR.1 hR'.1 hc hc'

theorem exists_mem_space_isCentredAt (F : EquivariantBoundaryVariety Λ K 0) (w : NormSphere F) : ∃ R ∈ F.X, w.1.IsCentredAt R := by
  obtain ⟨-, -, R, hR, hc⟩ := w.2.1
  exact ⟨R, hR, hc⟩

theorem subset_of_isAdmissibleIdeal {F : EquivariantBoundaryVariety Λ K 0} {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J) : ∀ R0 ∈ F.X, J R0 ⊆ R0 :=
  fun _ h => EmptyNormSphere.subset_of_isCoherentIdeal F.var hJ.1 h

theorem isMonomiallyBoundedAt_self (hM : ModelProperties Λ) (hN : NormalizedBlowupIsVariety Λ) (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) (w : NormSphere F)
    (h : IsMonomiallyBoundedAt s (fun R => (R : Set K)) w) : IsMonomiallyBoundedAt s s.1 w := by
  obtain ⟨R, hR, hc⟩ := (EmptyNormSphere.isMonomiallyBoundedAt_one_iff F s w).1 h
  obtain ⟨g, hg⟩ := (hN K 0 F F.X s.1 F.var F.inv s.2.1 s.2.2.1).2.2.1 R hR.1
  have hW := isNormalVariety_normalizedBlowup hM F s
  have hQ := hM.pullbackIdealQuasiCoherent K 0 F _ _ s.1 (isBlowupModel_normalizedBlowup F s) (isOpenSubspace_self hW) s.2
  refine EmptyNormSphere.isMonomiallyBoundedAt_of_pullback_eq_spanIn F s s.1 (subset_of_isAdmissibleIdeal s.2) w hR hc hg (ne_zero_of_eq_spanIn_singleton hW hQ.1 hR.1 hg) ?_
  intro f hf
  have := hQ.2.2 R hR.1 hf
  rw [hg] at this
  exact radicalIn_spanIn_singleton_subset this

theorem exists_pullback_boundaryIdeal_eq_spanIn (hP : ValuativePointProperties Λ) (F : EquivariantBoundaryVariety Λ K 0) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (s : StableModel F)
    {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hR : R ∈ normalizedBlowup F.X s.1) (hc : w.IsCentredAt R) :
    ∃ g, pullback F.X F.π R = spanIn R {g} := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hR
  obtain ⟨g, hg⟩ := hπ R0 hR0
  refine ⟨g, subset_antisymm ?_ ?_⟩
  · refine spanIn_subset_spanIn_of_le le_rfl ?_
    rintro f ⟨R1, hR1, hd1, hf⟩
    obtain ⟨O, hO, hOd⟩ := hP.cen_val w
    have h01 : R0 = R1 := F.var.2 R0 hR0 R1 hR1 O hO (hOd R0 (EmptyNormSphere.isCentredAt_of_dominates hc hd))
      (hOd R1 (EmptyNormSphere.isCentredAt_of_dominates hc hd1))
    subst h01
    rw [hg] at hf
    exact spanIn_subset_spanIn_of_le hd.1 (fun x hx => Submodule.subset_span hx) hf
  · refine spanIn_subset_spanIn_of_le le_rfl ?_
    rintro x rfl
    exact mem_pullback_of_dominates hR0 hd (by rw [hg]; exact Submodule.subset_span rfl)

theorem isMonomiallyBoundedAt_self_and_boundaryIdeal (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (hN : NormalizedBlowupIsVariety Λ) (F : EquivariantBoundaryVariety Λ K 0)
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (s : StableModel F) (w : NormSphere F) (h : IsMonomiallyBoundedAt s (fun R => (R : Set K)) w) :
    IsMonomiallyBoundedAt s s.1 w ∧ IsMonomiallyBoundedAt s F.π w := by
  refine ⟨isMonomiallyBoundedAt_self hM hN F s w h, ?_⟩
  obtain ⟨R, hR, hc⟩ := (EmptyNormSphere.isMonomiallyBoundedAt_one_iff F s w).1 h
  obtain ⟨g, hg⟩ := exists_pullback_boundaryIdeal_eq_spanIn hP F hπ s hR.1 hc
  exact EmptyNormSphere.isMonomiallyBoundedAt_boundaryIdeal_of_pullback_eq F s w hR hc hg
    (ne_zero_of_eq_spanIn_singleton (isNormalVariety_normalizedBlowup hM F s) (hM.var (isBlowupModel_normalizedBlowup F s)).2.2.2.1.1 hR.1 hg)

theorem idealNorm_idealMul_and_idealAdd (hP : ValuativePointProperties Λ) (F : EquivariantBoundaryVariety Λ K 0) {a b : IdealSheaf Λ K} (ha : F.IsAdmissibleIdeal F.X a) (hb : F.IsAdmissibleIdeal F.X b)
    (w : NormSphere F) : idealNorm F.X (idealMul a b) w.1 = idealNorm F.X a w.1 * idealNorm F.X b w.1 ∧
      idealNorm F.X (idealAdd a b) w.1 = max (idealNorm F.X a w.1) (idealNorm F.X b w.1) :=
  let h := hP.norm_ops F.var ha.1 hb.1 (exists_mem_space_isCentredAt F w)
  ⟨h.1, h.2.1⟩

theorem isMonomiallyBoundedAt_idealAdd (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) (a b : IdealSheaf Λ K) (w : NormSphere F)
    (ha : F.IsAdmissibleIdeal F.X a) (hb : F.IsAdmissibleIdeal F.X b) (hsa : IsMonomiallyBoundedAt s a w) (hsb : IsMonomiallyBoundedAt s b w) : IsMonomiallyBoundedAt s (idealAdd a b) w := by
  obtain ⟨R, hR, hc, Ta, hTa, hpa, hva⟩ := hsa
  obtain ⟨R', hR', hc', Tb, hTb, hpb, hvb⟩ := hsb
  obtain rfl := eq_of_isCentredAt_of_mem_logRegularLocus hP hM s hR hR' hc hc'
  refine ⟨R, hR, hc, Ta ∪ Tb, ?_, ?_, ?_⟩
  · rw [Finset.coe_union]; exact union_subset hTa hTb
  · refine spanIn_subset_spanIn_of_le le_rfl ?_
    rintro f ⟨R0, hR0, hd, hf⟩
    refine spanIn_subset_spanIn_of_le hd.1 ?_ hf
    rintro x (hx | hx)
    · exact spanIn_subset_spanIn_of_le le_rfl (fun y hy => Submodule.subset_span (by rw [Finset.coe_union]; exact Or.inl hy))
        (hpa (mem_pullback_of_dominates hR0 hd hx))
    · exact spanIn_subset_spanIn_of_le le_rfl (fun y hy => Submodule.subset_span (by rw [Finset.coe_union]; exact Or.inr hy))
        (hpb (mem_pullback_of_dominates hR0 hd hx))
  · intro m hm
    rw [(idealNorm_idealMul_and_idealAdd hP F ha hb w).2]
    rcases Finset.mem_union.1 hm with hm | hm
    · exact le_trans (hva m hm) (le_max_left _ _)
    · exact le_trans (hvb m hm) (le_max_right _ _)

theorem isMonomiallyBoundedAt_idealMul (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) (a b : IdealSheaf Λ K) (w : NormSphere F)
    (ha : F.IsAdmissibleIdeal F.X a) (hb : F.IsAdmissibleIdeal F.X b) (hsa : IsMonomiallyBoundedAt s a w) (hsb : IsMonomiallyBoundedAt s b w) : IsMonomiallyBoundedAt s (idealMul a b) w := by
  obtain ⟨R, hR, hc, Ta, hTa, hpa, hva⟩ := hsa
  obtain ⟨R', hR', hc', Tb, hTb, hpb, hvb⟩ := hsb
  obtain rfl := eq_of_isCentredAt_of_mem_logRegularLocus hP hM s hR hR' hc hc'
  refine ⟨R, hR, hc, Finset.image₂ (· * ·) Ta Tb, ?_, ?_, ?_⟩
  · intro m hm
    rw [Finset.coe_image₂] at hm
    obtain ⟨x, hx, y, hy, rfl⟩ := hm
    exact mul_mem_boundaryMonoid (hTa hx) (hTb hy)
  · refine spanIn_subset_spanIn_of_le le_rfl ?_
    rintro f ⟨R0, hR0, hd, hf⟩
    refine spanIn_subset_spanIn_of_le hd.1 ?_ hf
    rintro z ⟨x, hx, y, hy, rfl⟩
    have := Submodule.mul_mem_mul (M := Submodule.span R (Ta : Set K)) (N := Submodule.span R (Tb : Set K))
      (hpa (mem_pullback_of_dominates hR0 hd hx)) (hpb (mem_pullback_of_dominates hR0 hd hy))
    rw [Submodule.span_mul_span, ← Set.image2_mul, ← Finset.coe_image₂] at this
    exact this
  · intro m hm
    rw [(idealNorm_idealMul_and_idealAdd hP F ha hb w).1]
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.1 hm
    have hxR : x ∈ w.1.R := hc.1 (hTa hx).1
    have hyR : y ∈ w.1.R := hc.1 (hTb hy).1
    rw [w.1.mul x hxR y hyR]
    exact mul_le_mul (hva x hx) (hvb y hy) (w.1.nonneg y) (EmptyNormSphere.idealNorm_nonneg _ _ _)

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
