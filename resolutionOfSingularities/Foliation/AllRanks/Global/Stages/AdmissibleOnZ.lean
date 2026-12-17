import Foliation.AllRanks.Global.Stages.GaloisOrbitProduct

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_fixedSubalgebra_iff (K : IntermediateField k E) (B : Subalgebra k E) (S : Subgroup (E ≃ₐ[K] E)) (y : E) :
    y ∈ fixedSubalgebra K B S ↔ y ∈ B ∧ ∀ σ ∈ S, σ y = y := by
  unfold fixedSubalgebra
  show y ∈ B ∧ y ∈ Subalgebra.restrictScalars k (IntermediateField.fixedField S).toSubalgebra ↔ _
  rw [Subalgebra.mem_restrictScalars, IntermediateField.mem_toSubalgebra, IntermediateField.mem_fixedField_iff]

theorem fixedSubalgebra_awayE (K : IntermediateField k E) (B : Subalgebra k E) (S : Subgroup (E ≃ₐ[K] E)) {h : E}
    (hhB : h ∈ B) (hh0 : h ≠ 0) (hfix : ∀ σ ∈ S, σ h = h) :
    fixedSubalgebra K (awayE B h) S = awayE (fixedSubalgebra K B S) h := by
  have hhA : h ∈ fixedSubalgebra K B S := (mem_fixedSubalgebra_iff K B S h).2 ⟨hhB, hfix⟩
  apply le_antisymm
  · intro y hy
    rw [mem_fixedSubalgebra_iff] at hy
    obtain ⟨hyB, hyf⟩ := hy
    obtain ⟨b, hb, n, rfl⟩ := exists_eq_div_pow_of_mem_awayE B h hhB hyB
    have hpn : h ^ n ≠ 0 := pow_ne_zero _ hh0
    have hbfix : ∀ σ ∈ S, σ b = b := by
      intro σ hσ
      have e := hyf σ hσ
      rw [map_div₀, map_pow, hfix σ hσ] at e
      exact (div_left_inj' hpn).1 e
    have hbA : b ∈ fixedSubalgebra K B S := (mem_fixedSubalgebra_iff K B S b).2 ⟨hb, hbfix⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact (awayE _ h).mul_mem (subalgebra_le_awayE _ h hbA) ((awayE _ h).pow_mem (inv_mem_awayE_self _ h) n)
  · unfold awayE
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | hy)
    · obtain ⟨hyB, hyf⟩ := (mem_fixedSubalgebra_iff K B S y).1 hy
      exact (mem_fixedSubalgebra_iff K _ S y).2 ⟨Algebra.subset_adjoin (Or.inl hyB), hyf⟩
    · rw [Set.mem_singleton_iff.1 hy]
      refine (mem_fixedSubalgebra_iff K _ S _).2 ⟨Algebra.subset_adjoin (Or.inr rfl), fun σ hσ => ?_⟩
      rw [map_inv₀, hfix σ hσ]

theorem existsUnique_lift_prime_liesOver_awayE (K : IntermediateField k E) {B : Subalgebra k E} {h : E} (hhB : h ∈ B) (hh0 : h ≠ 0)
    {x : Subalgebra k K} {Qx : Ideal B} (hQx : Qx.IsPrime) (hhQ : h ∉ idealSet Qx) (hlox : LiesOverPoint K B Qx x)
    (hQxu : ∀ Q : Ideal B, Q.IsPrime ∧ LiesOverPoint K B Q x → Q = Qx) :
    ∃! Q : Ideal (awayE B h), Q.IsPrime ∧ LiesOverPoint K (awayE B h) Q x := by
  obtain ⟨Q3, hQ3, hQ3m⟩ := CentreLocus.exists_prime_awayE_over B hhB hh0 hQx hhQ
  have htr : idealSet Q3 ∩ (B : Set E) = idealSet Qx := CentreLocus.prime_awayE_trace_eq hhB hQx hhQ hQ3m
  refine ⟨Q3, ⟨hQ3, FieldCriterion.liesOver_of_le_of_inter_eq K (subalgebra_le_awayE B h) hQ3 htr hlox⟩, ?_⟩
  rintro Q'' ⟨hQ'', hlo''⟩
  have hq' : (Q''.comap (Subalgebra.inclusion (subalgebra_le_awayE B h))).IsPrime := Ideal.IsPrime.comap _ (hK := hQ'')
  have hloq := (liesOver_awayE_iff K hhB hh0 Q'' hQ'' x).1 hlo''
  have hq'eq := hQxu _ ⟨hq', hloq⟩
  have hQ3c : Q3.comap (Subalgebra.inclusion (subalgebra_le_awayE B h)) = Qx := by
    ext y
    rw [Ideal.mem_comap, ← coe_mem_idealSet_iff' Qx, ← coe_mem_idealSet_iff' Q3, ← htr]
    exact ⟨fun h => ⟨h, y.2⟩, fun h => h.1⟩
  letI := (Subalgebra.inclusion (subalgebra_le_awayE B h)).toRingHom.toAlgebra
  haveI := awayE_isLocalization_away B h hhB hh0
  have e1 := IsLocalization.map_under (Submonoid.powers (⟨h, hhB⟩ : B)) (awayE B h) Q''
  have e2 := IsLocalization.map_under (Submonoid.powers (⟨h, hhB⟩ : B)) (awayE B h) Q3
  rw [← e1, ← e2]
  congr 1
  exact hq'eq.trans hQ3c.symm

theorem exists_good_invariant_localization [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π)
    (Yl : Model k K) (Cs : ChartFamily k E) (Bx : Subalgebra k E) (Sx : Subgroup (E ≃ₐ[K] E)) (x : Subalgebra k K)
    (hEt : IsEtaleChart K Cs Bx) (hBX : ∀ Q : Ideal Bx, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K Bx Q R)
    (hstab : ∀ σ ∈ Sx, autImage K σ Bx = Bx) (huniq : ∃! Q : Ideal Bx, Q.IsPrime ∧ LiesOverPoint K Bx Q x)
    (hinv : ∀ P : Ideal (fixedSubalgebra K Bx Sx), P.IsPrime → EtaleOverCoarseAt K Yl (fixedSubalgebra K Bx Sx) (idealSet P))
    (hadm : IsAdmissibleCoverE K X π (fixedSubalgebra K Bx Sx) Bx)
    (hgN : ∀ Q : Ideal Bx, Q.IsPrime → ∃ h ∈ Bx, h ∉ idealSet Q ∧ goodFnOfIsGood K F X π (awayE Bx h)) :
    ∃ Bx' : Subalgebra k E, IsEtaleChart K Cs Bx' ∧ (∀ σ ∈ Sx, autImage K σ Bx' = Bx') ∧
      (∃! Q : Ideal Bx', Q.IsPrime ∧ LiesOverPoint K Bx' Q x) ∧
      (∀ P : Ideal (fixedSubalgebra K Bx' Sx), P.IsPrime → EtaleOverCoarseAt K Yl (fixedSubalgebra K Bx' Sx) (idealSet P)) ∧
      IsAdmissibleCoverE K X π (fixedSubalgebra K Bx' Sx) Bx' ∧ goodFnOfIsGood K F X π Bx' := by
  obtain ⟨Qx, ⟨hQx, hlox⟩, hQxu⟩ := huniq
  obtain ⟨h, hhB, hhQ, hGh⟩ := hgN Qx hQx
  have hh0 : h ≠ 0 := ne_zero_of_not_mem_idealSet hhQ
  have hor : ∀ σ ∈ Sx, σ h ∈ Bx ∧ σ h ∉ idealSet Qx := by
    intro σ hσ
    have hmem : σ h ∈ Bx := by
      rw [← hstab σ hσ]; exact Subalgebra.mem_map.2 ⟨h, hhB, rfl⟩
    refine ⟨hmem, fun hin => hhQ ?_⟩
    have hps := idealSet_eq_image_of_unique_liesOver K (hstab σ hσ) hQx hlox (fun Q hQ => hQxu Q hQ)
    rw [hps] at hin
    obtain ⟨y, hy, hye⟩ := hin
    rw [← σ.injective hye]; exact hy
  obtain ⟨h', hh'def⟩ : ∃ h', h' = galoisOrbitProd K hKE Sx h := ⟨_, rfl⟩
  have hh'B : h' ∈ Bx ∧ h' ∉ idealSet Qx := by
    rw [hh'def]
    exact galoisOrbitProd_induction K hKE Sx h (fun y => y ∈ Bx ∧ y ∉ idealSet Qx) ⟨Bx.one_mem, one_not_mem_idealSet_of_isPrime hQx⟩
      (fun a b ha hb => ⟨Bx.mul_mem ha.1 hb.1, mul_not_mem_idealSet hQx ha.1 hb.1 ha.2 hb.2⟩) hor
  have hh'0 : h' ≠ 0 := ne_zero_of_not_mem_idealSet hh'B.2
  have hfix : ∀ σ ∈ Sx, σ h' = h' := fun σ hσ => by rw [hh'def]; exact apply_galoisOrbitProd K hKE Sx h hσ
  have hh'A : h' ∈ fixedSubalgebra K Bx Sx := (mem_fixedSubalgebra_iff K Bx Sx h').2 ⟨hh'B.1, hfix⟩
  have hinvEq := fixedSubalgebra_awayE K Bx Sx hh'B.1 hh'0 hfix
  obtain ⟨hAB, hNB, hint, hetA⟩ := hadm
  refine ⟨awayE Bx h', CentreLocus.isEtaleChart_awayE K hEt hh'B.1 hh'0, fun σ hσ => ?_,
    existsUnique_lift_prime_liesOver_awayE K hh'B.1 hh'0 hQx hh'B.2 hlox (fun Q hQ => hQxu Q hQ), ?_, ?_, ?_⟩
  · rw [autImage_awayE_eq K σ Bx h', hstab σ hσ, hfix σ hσ]
  · rw [hinvEq]
    intro P hP
    have hP0 : (P.comap (Subalgebra.inclusion (subalgebra_le_awayE (fixedSubalgebra K Bx Sx) h'))).IsPrime :=
      Ideal.IsPrime.comap _ (hK := hP)
    obtain ⟨A₀, hA₀, hA₀Y, g, hgA, hgP0, -, het⟩ := hinv _ hP0
    have hg0 : g ≠ 0 := ne_zero_of_not_mem_idealSet hgP0
    have hgP : g ∉ idealSet P := by
      rintro ⟨y, hy, hye⟩
      apply hgP0
      refine ⟨⟨g, hgA⟩, ?_, rfl⟩
      show Subalgebra.inclusion (subalgebra_le_awayE (fixedSubalgebra K Bx Sx) h') ⟨g, hgA⟩ ∈ P
      have : Subalgebra.inclusion (subalgebra_le_awayE (fixedSubalgebra K Bx Sx) h') ⟨g, hgA⟩ = y := Subtype.ext hye.symm
      rw [this]; exact hy
    have het2 : IsEtaleOver (Statement.mapToExtension K A₀) (awayE (awayE (fixedSubalgebra K Bx Sx) h') g) := by
      rw [CentreLocus.awayE_comm]
      exact isEtaleOver_trans het
        (isEtaleOver_awayE _ h' (subalgebra_le_awayE _ g hh'A) hh'0)
    exact ⟨A₀, hA₀, hA₀Y, g, subalgebra_le_awayE _ h' hgA, hgP, het2.1, het2⟩
  · rw [hinvEq]
    refine ⟨CentreLocus.awayE_mono hAB h', CentreLocus.isNormalDomE_awayE hNB hh'B.1 hh'0, fun y hy => ?_, fun Q' hQ' hoff' => ?_⟩
    · obtain ⟨b, hb, n, rfl⟩ := exists_eq_div_pow_of_mem_awayE Bx h' hh'B.1 hy
      rw [div_eq_mul_inv, ← inv_pow]
      refine IsIntegral.mul (isIntegral_mono_subalgebra (subalgebra_le_awayE _ h') (hint b hb)) ?_
      have hm : (h'⁻¹) ^ n ∈ awayE (fixedSubalgebra K Bx Sx) h' :=
        (awayE _ h').pow_mem (inv_mem_awayE_self _ h') n
      exact isIntegral_algebraMap (x := (⟨(h'⁻¹) ^ n, hm⟩ : awayE (fixedSubalgebra K Bx Sx) h'))
    · have hQ : (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE Bx h'))).IsPrime := Ideal.IsPrime.comap _ (hK := hQ')
      have hoffQ : PrimeOffZ K X π Bx (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE Bx h'))) := by
        obtain ⟨R, hR, hl, h1⟩ := hoff'
        exact ⟨R, hR, (liesOver_awayE_iff K hh'B.1 hh'0 Q' hQ' R).1 hl, h1⟩
      obtain ⟨-, g, hgB, hgQ, hetg⟩ := hetA _ hQ hoffQ
      have hg0 : g ≠ 0 := ne_zero_of_not_mem_idealSet hgQ
      have hgQ' : g ∉ idealSet Q' := by
        rintro ⟨y, hy, hye⟩
        apply hgQ
        refine ⟨⟨g, hgB⟩, ?_, rfl⟩
        show Subalgebra.inclusion (subalgebra_le_awayE Bx h') ⟨g, hgB⟩ ∈ Q'
        have : Subalgebra.inclusion (subalgebra_le_awayE Bx h') ⟨g, hgB⟩ = y := Subtype.ext hye.symm
        rw [this]; exact hy
      refine ⟨CentreLocus.awayE_mono hAB h', g, subalgebra_le_awayE Bx h' hgB, hgQ', ?_⟩
      rw [CentreLocus.awayE_comm]
      exact isEtaleOver_awayE_awayE hetg hh'A hh'0
  · obtain ⟨r, hr, hrB⟩ : ∃ r, galoisOrbitProd K hKE Sx h = h * r ∧ r ∈ Bx := by
      classical
      refine ⟨_, galoisOrbitProd_eq_mul_prod_erase K hKE Sx h, ?_⟩
      refine Subalgebra.prod_mem _ (fun y hy => ?_)
      have hy' := Finset.mem_of_mem_erase hy
      rw [Set.Finite.mem_toFinset] at hy'
      obtain ⟨σ, hσ, rfl⟩ := hy'
      exact (hor σ hσ).1
    rw [← hh'def] at hr
    have hr0 : r ≠ 0 := by
      rintro rfl; rw [mul_zero] at hr; exact hh'0 hr
    rw [hr, InitialCharts.awayE_mul_eq_awayE_awayE Bx hhB hrB hh0 hr0]
    exact goodPP1_awayE K hKE F X π hXv hπ (awayE Bx h) (InvariantIdeals.awayIn_fg _ hNB.1 h)
      (le_fracE_of_forall_mem_fracE K (CentreLocus.isEtaleChart_awayE K hEt hhB hh0).2.1) (exists_liesOver_awayE_of_forall_prime K Bx h hBX)
      (subalgebra_le_awayE Bx h hrB) hr0 hGh

theorem lastStageAdmissibleOnZ_goodPP1_of_quotientChartAtZ (hKM : QuotientChartAtZ (k := k) (E := E) goodFnOfIsGood)
    (hGN : GoodNearPrimesPassesToEtaleCharts (k := k) (E := E) goodFnOfIsGood) : LastStageAdmissibleOnZ (k := k) (E := E) goodFnOfIsGood := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hgood x hx hoff
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  obtain ⟨-, hXv, hπ, -, -, -, -, -, -, -⟩ := id hcov
  obtain ⟨Bx, Sx, hEt, hstab, huniq, hinv, hadm⟩ := hKM hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch x hx hoff
  have hsys := hch.2.2.2.1 S.length le_rfl
  have hW := exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch S.length le_rfl
  have hBY := etaleChartPrimesLieOverPoints _ hk hk0 hE K hKE F X π V Y CS hcov P hP (S.coarseSpace S.length) (sys S.length) hsys hW Bx hEt
  have hBX := exists_liesOver_base_of_isOpenIn_model hW Bx hBY
  obtain ⟨Bx', h1, h2, h3, h4, h5, h6⟩ := exists_good_invariant_localization K hKE F X π hXv hπ (S.coarseSpace S.length) ((sys S.length).charts K) Bx Sx x
    hEt hBX hstab huniq hinv hadm (hGN hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch hgood Bx hEt)
  exact ⟨Bx', Sx, isEtaleChart_of_isEtaleChart_lastStage hch h1, h2, h3, h4, h5, h6⟩

theorem finalPointsHaveGoodEtaleCharts_goodPP1_of_quotientChartAtZ_of_goodNearPrimesPassesToEtaleCharts (hKM : QuotientChartAtZ (k := k) (E := E) goodFnOfIsGood)
    (hGN : GoodNearPrimesPassesToEtaleCharts (k := k) (E := E) goodFnOfIsGood) : FinalPointsHaveGoodEtaleCharts (k := k) (E := E) goodFnOfIsGood :=
  finalPointsHaveGoodEtaleCharts_goodPP1_of_lastStageAdmissibleOnZ (lastStageAdmissibleOnZ_goodPP1_of_quotientChartAtZ hKM hGN)

end Foliation.AllRanks.Global.Stages
