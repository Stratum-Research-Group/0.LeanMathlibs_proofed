import Foliation.Curves.GlobalStep.SecondBlowupBasics

namespace Foliation.Curves.GlobalStep.GluingDivisorData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isCosupportedIn_of_powIdeal_subset {V : Model k K} {a c π : IdealSheaf k K} (hc : ∀ R ∈ V, spanIn R (c R) = c R) (n : ℕ)
    (hsub : ∀ R ∈ V, powIdeal a n R ⊆ c R) (ha : IsCosupportedIn V a π) : IsCosupportedIn V c π := by
  intro R hR f hf
  obtain ⟨hfR, e, he⟩ := ha R hR hf
  refine ⟨hfR, e * n, ?_⟩
  rw [hc R hR, pow_mul]
  apply hsub R hR
  unfold powIdeal
  exact Submodule.pow_mem_pow _ he n

theorem submodule_pow_le_pow {R : Subalgebra k K} {I J : Submodule R K} (h : I ≤ J) (n : ℕ) : I ^ n ≤ J ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih h

end

section main
variable {k K : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
variable (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β)
include hX hF

theorem isCosupportedIn_aT : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.tauBracket (pullback W β) :=
  isCosupportedIn_of_powIdeal_subset (subset_and_spanIn_eq_of_isCoherentIdeal hX hF G G.isTwistedBracketPower_centre.1 · · |>.2) G.tauMult G.isTwistedBracketPower_centre.2.1 G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart.2.1

theorem isCosupportedIn_twistedTauBracket : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.twistedTauBracket (pullback W β) :=
  isCosupportedIn_of_powIdeal_subset (subset_and_spanIn_eq_of_isCoherentIdeal hX hF G G.isTwistedBracketPower_twisted.1 · · |>.2) G.tauMult G.isTwistedBracketPower_twisted.2.1 G.twistedPowIdeal_spec.2.2.2.2

theorem negLogIdealNorm_firstCentreIdeal_secondCentreIdeal_eq (w : AnalyticFrameLocus W β) (hw : 0 ≤ G.blowupData.pairData.χ w) :
    negLogIdealNorm G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal w.pt = G.tauMult * G.tauBracketValMin w ∧ negLogIdealNorm G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal w.pt = G.tauMult * G.twistedTauBracketValMin w := by
  have hW := isVariety_base hX hF
  have hβ : IsCoherentIdeal W β := hF.2.1
  set A := G.blowupData.pairData with hA
  have hmem : w ∈ tube W β A.chiNonnegPart₀ := by
    rw [(tubeOfChiPartEqNonnegLocus k K D X W β hX hF A).1]; exact hw
  obtain ⟨R, hR, hc⟩ := hmem
  have hχv : IsNormalVariety A.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ (isVariety_normalizedBlowup₀ hX hF A) (isOpenIn_chiNonnegPart₀ hX hF A) ⟨R, hR⟩
  have hV₀v : IsNormalVariety A.structureSpace₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ (isVariety_normalizedBlowup₀ hX hF A) (isOpenIn_structureSpace₀ A) ⟨R, chiNonnegPart₀_subset_structureSpace₀ A hR⟩
  have hcw : ∃ R ∈ A.chiNonnegPart₀, w.pt.HasCenter R := ⟨R, hR, hc⟩
  have hIbχ : IsCoherentIdeal A.chiNonnegPart₀ G.bIdeal := GluingDivisorData.isCoherentIdeal_of_subset (isCoherentIdeal_Ib G) (chiNonnegPart₀_subset_structureSpace₀ A)
  have hcIbχ : IsCosupportedIn A.chiNonnegPart₀ G.bIdeal (pullback W β) := isCosupportedIn_of_subset (isCosupportedIn_Ib G) (chiNonnegPart₀_subset_structureSpace₀ A)
  have hbW : IsFrameBlowupModel W β A.normalizedBlowup₀ := isFrameBlowupModel_normalizedBlowup₀ hX hF A
  have hpaT := inorm_pos_of_isCosupportedIn hW hβ hbW (isOpenIn_chiNonnegPart₀ hX hF A) G.isTwistedBracketPower_centre.1 (isCosupportedIn_aT hX hF G) w hR hc
  have hpaTp := inorm_pos_of_isCosupportedIn hW hβ hbW (isOpenIn_chiNonnegPart₀ hX hF A) G.isTwistedBracketPower_twisted.1 (isCosupportedIn_twistedTauBracket hX hF G) w hR hc
  have hpIb := inorm_pos_of_isCosupportedIn hW hβ hbW (isOpenIn_chiNonnegPart₀ hX hF A) hIbχ hcIbχ w hR hc
  have hIbval : negLogIdealNorm A.chiNonnegPart₀ G.bIdeal w.pt = G.tauMult * G.bFun w := by
    have h1 : idealNorm A.chiNonnegPart₀ G.bIdeal w.pt = idealNorm A.structureSpace₀ G.bIdeal w.pt := (ChartProperties.valuationPointAxioms k).norm_res hV₀v (chiNonnegPart₀_subset_structureSpace₀ A) hcw
    unfold negLogIdealNorm; rw [h1]
    exact G.isTauAndBIdeals.2.2.2.2.2.2.2.2.2.2 w ⟨R, chiNonnegPart₀_subset_structureSpace₀ A hR, hc⟩
  have hm : (0 : ℝ) < G.tauMult := by exact_mod_cast m_pos G
  have hIbM : IsCoherentIdeal A.chiNonnegPart₀ (powIdeal G.bIdeal G.twistExp) := ((ChartProperties.idealSheafAxioms k).ops hIbχ hIbχ).2.2.1 G.twistExp
  have hpIbM : 0 < idealNorm A.chiNonnegPart₀ (powIdeal G.bIdeal G.twistExp) w.pt := by
    rw [inorm_powIdeal hχv hIbχ hcw]; exact pow_pos hpIb _
  constructor
  · show negLogIdealNorm A.chiNonnegPart₀ (addIdeal G.tauBracket G.bIdeal) w.pt = _
    rw [negLogIdealNorm_addIdeal_eq_min hχv G.isTwistedBracketPower_centre.1 hIbχ hcw hpaT hpIb, hIbval]
    unfold tauBracketValMin tauBracketVal
    rw [mul_min_of_nonneg _ _ hm.le, mul_div_cancel₀ _ hm.ne']
  · show negLogIdealNorm A.chiNonnegPart₀ (addIdeal G.twistedTauBracket (powIdeal G.bIdeal G.twistExp)) w.pt = _
    rw [negLogIdealNorm_addIdeal_eq_min hχv G.isTwistedBracketPower_twisted.1 hIbM hcw hpaTp hpIbM, negLogIdealNorm_powIdeal hχv hIbχ hcw, hIbval]
    unfold twistedTauBracketValMin twistedTauBracketVal
    rw [mul_min_of_nonneg _ _ hm.le, mul_div_cancel₀ _ hm.ne']
    congr 1; ring

end main

section main2
variable {k K : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
variable (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β)
include hX hF

theorem exists_generators_firstCentreIdeal_secondCentreIdeal_of_mem_Sig' {R : Subalgebra k K} (hR : R ∈ G.centreBlowup) : ∃ e₁ e₂ : K, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧
    pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) R = spanIn R {e₁} ∧
    pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal) R = spanIn R {e₂} := by
  have hne := v₀'_nonempty_of_mem_Sig' G hR
  have hV := isVariety_V₀' hX hF G hne
  have hS := isVariety_Sig' hX hF G hne
  have hloc : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hS hR
  obtain ⟨R₀, hR₀, hd, j, -, hj0, hpj⟩ := pull_eq_span_of_mem_nbl hV hR
  rw [((ChartProperties.idealSheafAxioms k).pull_ops hV hloc ⟨R₀, hR₀, hd⟩).1] at hpj
  obtain ⟨e₁, h1, he1⟩ := principal_left_of_mulIdeal_principal hloc (spanIn_pull_eq _ _ _) hj0 hpj
  obtain ⟨e₂, h2, he2⟩ := principal_right_of_mulIdeal_principal hloc (spanIn_pull_eq _ _ _) hj0 hpj
  exact ⟨e₁, e₂, h1, h2, he1, he2⟩

theorem extendByUnitIdeal_secondCentreIdeal_subset_icl_pow_firstCentreIdeal (h4 : BracketPushforwardIntegralClosureBound.{u}) {R₀ : Subalgebra k K} (_hR₀ : R₀ ∈ G.blowupData.pairData.chiOrPsiLeOnePart) :
    extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal R₀ ⊆ Desingularization.LogRegularModels.integralClosureIdeal R₀ (powIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) G.twistExp R₀) := by
  by_cases h : R₀ ∈ G.blowupData.pairData.chiNonnegPart₀
  · have e1 : extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal R₀ = G.firstCentreIdeal R₀ := if_pos h
    have e2 : extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal R₀ = G.secondCentreIdeal R₀ := if_pos h
    have ep : powIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) G.twistExp R₀ = powIdeal G.firstCentreIdeal G.twistExp R₀ := by unfold powIdeal; rw [e1]
    rw [e2, ep]
    have hicl := (ChartProperties.integralClosureAxioms k).span (R := R₀) (I := powIdeal G.firstCentreIdeal G.twistExp R₀)
    have hps : ∀ I : IdealSheaf k K, I R₀ ⊆ G.firstCentreIdeal R₀ → powIdeal I G.twistExp R₀ ⊆ Desingularization.LogRegularModels.integralClosureIdeal R₀ (powIdeal G.firstCentreIdeal G.twistExp R₀) := by
      intro I hI x hx
      apply hicl.2.2.1
      apply Submodule.subset_span
      unfold powIdeal at hx ⊢
      exact (submodule_pow_le_pow (Submodule.span_mono hI) G.twistExp) hx
    have haT : G.tauBracket R₀ ⊆ G.firstCentreIdeal R₀ := fun x hx => Submodule.subset_span (Or.inl hx)
    have hIb : G.bIdeal R₀ ⊆ G.firstCentreIdeal R₀ := fun x hx => Submodule.subset_span (Or.inr hx)
    have h1 : G.twistedTauBracket R₀ ⊆ Desingularization.LogRegularModels.integralClosureIdeal R₀ (powIdeal G.firstCentreIdeal G.twistExp R₀) :=
      ((h4 k K D X W β hX hF G).1 R₀ h).trans ((ChartProperties.integralClosureAxioms k).mono le_rfl (hps G.tauBracket haT))
    have h2 : powIdeal G.bIdeal G.twistExp R₀ ⊆ Desingularization.LogRegularModels.integralClosureIdeal R₀ (powIdeal G.firstCentreIdeal G.twistExp R₀) := hps G.bIdeal hIb
    show spanIn R₀ (G.twistedTauBracket R₀ ∪ powIdeal G.bIdeal G.twistExp R₀) ⊆ _
    rw [← hicl.1]
    exact Submodule.span_mono (Set.union_subset h1 h2)
  · have e1 : extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal R₀ = (R₀ : Set K) := if_neg h
    have e2 : extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal R₀ = (R₀ : Set K) := if_neg h
    rw [e2]
    intro x hx
    have h1 : (1 : K) ∈ powIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) G.twistExp R₀ :=
      one_mem_powIdeal (by rw [e1]; exact R₀.one_mem) G.twistExp
    apply ((ChartProperties.integralClosureAxioms k).span (R := R₀) (I := powIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) G.twistExp R₀)).2.2.1
    have : x = (⟨x, hx⟩ : R₀) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem div_pow_mem_of_mem_Sig' (h4 : BracketPushforwardIntegralClosureBound.{u}) {R : Subalgebra k K} (hR : R ∈ G.centreBlowup) {e₁ e₂ : K} (h1 : e₁ ≠ 0)
    (he1 : pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) R = spanIn R {e₁})
    (he2 : pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal) R = spanIn R {e₂}) : e₂ / e₁ ^ G.twistExp ∈ R := by
  have hne := v₀'_nonempty_of_mem_Sig' G hR
  have hV := isVariety_V₀' hX hF G hne
  have hS := isVariety_Sig' hX hF G hne
  have hloc : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hS hR
  obtain ⟨R₀, hR₀, hd, -⟩ := pull_eq_span_of_mem_nbl hV hR
  have hN : IsNormal R := fun x hx => (Compat.Algebra.normalizedBlowupIntegrallyClosed k) K _ _ R hR x hx
  set X₀ := powIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) G.twistExp R₀ with hX₀
  have hsp := (ChartProperties.integralClosureAxioms k).span (R := R) (I := X₀)
  have hmem : e₂ ∈ Desingularization.LogRegularModels.integralClosureIdeal R X₀ := by
    have : e₂ ∈ pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal) R := he2 ▸ mem_spanIn_singleton_self R e₂
    rw [pull_eq_spanIn hV _ hR₀ hloc hd] at this
    rw [← hsp.1]
    refine Submodule.span_mono ?_ this
    refine (extendByUnitIdeal_secondCentreIdeal_subset_icl_pow_firstCentreIdeal hX hF G h4 hR₀).trans ?_
    exact (ChartProperties.integralClosureAxioms k).mono hd.1 (fun x hx => hsp.2.2.1 (Submodule.subset_span hx))
  have hXe : Desingularization.LogRegularModels.integralClosureIdeal R X₀ = spanIn R {e₁ ^ G.twistExp} := by
    rw [← hsp.2.1, hX₀, ← pull_eq_spanIn hV (powIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) G.twistExp) hR₀ hloc hd, ((ChartProperties.idealSheafAxioms k).pull_ops (I := extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) (J := extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) hV hloc
      ⟨R₀, hR₀, hd⟩).2.2 G.twistExp,
      IdealExtension.powIdeal_eq_spanIn_pow he1 G.twistExp, (ChartProperties.integralClosureAxioms k).span.2.1, (ChartProperties.integralClosureAxioms k).princ hN]
  rw [hXe] at hmem
  unfold spanIn at hmem
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  rw [Subalgebra.smul_def, smul_eq_mul] at hr
  rw [← hr]
  field_simp
  exact r.2

omit hX hF in

theorem defectIdeal_eq_spanIn {R : Subalgebra k K} (m' : ℕ) {e₁ e₂ : K} (h1 : e₁ ≠ 0)
    (he1 : pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) R = spanIn R {e₁})
    (he2 : pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal) R = spanIn R {e₂}) :
    G.defectIdeal m' R = spanIn R {(e₂ / e₁ ^ G.twistExp) ^ (m' / (G.tauMult * G.deltaDiffMult))} := by
  set n := m' / (G.tauMult * G.deltaDiffMult)
  apply le_antisymm
  · unfold defectIdeal spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    rintro y ⟨f₁, f₂, hf1, hpf1, hpf2, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    have hf1m : f₁ ∈ spanIn R {e₁} := by
      rw [← he1, hpf1]; exact Submodule.subset_span (Set.mem_singleton f₁)
    have he1m : e₁ ∈ spanIn R {f₁} := by
      have : e₁ ∈ pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) R := by rw [he1]; exact mem_spanIn_singleton_self R e₁
      rw [hpf1] at this; exact this
    have hf2m : f₂ ∈ spanIn R {e₂} := by
      rw [← he2, hpf2]; exact Submodule.subset_span (Set.mem_singleton f₂)
    unfold spanIn at hf1m he1m hf2m
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hf1m he1m hf2m
    obtain ⟨u, hu⟩ := hf1m
    obtain ⟨u', hu'⟩ := he1m
    obtain ⟨v, hv⟩ := hf2m
    rw [Subalgebra.smul_def, smul_eq_mul] at hu hu' hv
    have hu0 : (u : K) ≠ 0 := by rintro h; rw [h, zero_mul] at hu; exact hf1 hu.symm
    have huu : (u' : K) * u = 1 := by
      have : (u' : K) * (u * e₁) = e₁ := by rw [hu]; exact hu'
      have : ((u' : K) * u) * e₁ = 1 * e₁ := by rw [one_mul, mul_assoc]; exact this
      exact mul_right_cancel₀ h1 this
    refine ⟨⟨((v : K) * (u' : K) ^ G.twistExp) ^ n, Subalgebra.pow_mem _ (Subalgebra.mul_mem _ v.2
      (Subalgebra.pow_mem _ u'.2 _)) _⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show ((v : K) * (u' : K) ^ G.twistExp) ^ n * (e₂ / e₁ ^ G.twistExp) ^ n = (f₂ / f₁ ^ G.twistExp) ^ n
    rw [← mul_pow, ← hu, ← hv]
    congr 1
    have hu'' : (u' : K) = (u : K)⁻¹ := eq_inv_of_mul_eq_one_left huu
    rw [hu'', inv_pow, mul_pow]
    field_simp
  · unfold defectIdeal spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact Submodule.subset_span ⟨e₁, e₂, h1, he1, he2, rfl⟩

theorem principal_defectIdeal {R : Subalgebra k K} (hR : R ∈ G.centreBlowup) (m' : ℕ) : IsPrincipalAt (G.defectIdeal m') R := by
  obtain ⟨e₁, e₂, h1, -, he1, he2⟩ := exists_generators_firstCentreIdeal_secondCentreIdeal_of_mem_Sig' hX hF G hR
  exact ⟨_, defectIdeal_eq_spanIn G m' h1 he1 he2⟩

theorem principal_tauPowIdeal {R : Subalgebra k K} (hR : R ∈ G.centreBlowup) (m' : ℕ) : IsPrincipalAt (G.tauPowIdeal m') R := by
  have hne := v₀'_nonempty_of_mem_Sig' G hR
  have hS := isVariety_Sig' hX hF G hne
  have hloc : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hS hR
  obtain ⟨R₀, hR₀, hd⟩ := over_nbl_self _ _ R hR
  have hR₀V : R₀ ∈ G.blowupData.pairData.structureSpace₀ := v₀'_subset_structureSpace₀ G.blowupData.pairData hR₀
  have hV₀v : IsNormalVariety G.blowupData.pairData.structureSpace₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ (isVariety_normalizedBlowup₀ hX hF G.blowupData.pairData) (isOpenIn_structureSpace₀ G.blowupData.pairData) ⟨R₀, hR₀V⟩
  obtain ⟨g, hg⟩ := principal_Iτ G R₀ hR₀V
  refine ⟨g ^ (m' / G.tauMult), ?_⟩
  show pullback G.blowupData.pairData.structureSpace₀ (powIdeal G.Iτ (m' / G.tauMult)) R = _
  rw [pull_eq_spanIn hV₀v _ hR₀V hloc hd, IdealExtension.powIdeal_eq_spanIn_pow hg, Seeing.spanIn_spanIn_of_le hd.1]

theorem principal_pull_secondBlowupCentre_of_mem_nbl (m' : ℕ) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup G.centreBlowup (G.secondBlowupCentre m')) :
    IsPrincipalAt (pullback G.centreBlowup (G.secondBlowupCentre m')) R := by
  obtain ⟨R₁, hR₁, -⟩ := id hR
  have hS := isVariety_Sig' hX hF G (v₀'_nonempty_of_mem_Sig' G hR₁)
  obtain ⟨-, -, -, j, -, -, h⟩ := pull_eq_span_of_mem_nbl hS hR
  exact ⟨j, h⟩

end main2

end Foliation.Curves.GlobalStep.GluingDivisorData

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep GluingDivisorData

universe u

theorem secondBlowupIdealsInvertible_of_bracketPushforwardIntegralClosureBound' (h4 : BracketPushforwardIntegralClosureBound.{u}) : SecondBlowupIdealsInvertible.{u} := by
  intro k K _ _ _ _ D X W β hX hF G
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨⟨G.tauMult * G.deltaDiffMult, Nat.mul_pos (m_pos G) G.isDeltaDiffIdeal.1, dvd_refl _⟩, fun m' _ => ⟨fun w hw => negLogIdealNorm_firstCentreIdeal_secondCentreIdeal_eq hX hF G w hw,
    fun R hR => by
      obtain ⟨e₁, e₂, -, -, he1, he2⟩ := exists_generators_firstCentreIdeal_secondCentreIdeal_of_mem_Sig' hX hF G hR
      exact ⟨⟨e₁, he1⟩, ⟨e₂, he2⟩⟩,
    fun R hR e₁ e₂ h1 he1 he2 => div_pow_mem_of_mem_Sig' hX hF G h4 hR h1 he1 he2,
    fun R hR => ⟨principal_defectIdeal hX hF G hR m', principal_tauPowIdeal hX hF G hR m'⟩, fun R hR => principal_pull_secondBlowupCentre_of_mem_nbl hX hF G m' hR⟩⟩

end Foliation.Curves.GlobalStep
