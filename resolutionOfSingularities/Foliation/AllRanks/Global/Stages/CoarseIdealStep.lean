import Foliation.AllRanks.Global.Stages.CoarseIdealStepInputs
import Foliation.AllRanks.Global.Stages.OpenInModelCosupport

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra ChartGradings Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep

universe u

section Help

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem mem_nonUnits_toE_of_mem_nonUnits {R : Subalgebra k K} {x : K} (hx : x ∈ nonUnits R) : (x : E) ∈ nonUnits (Statement.mapToExtension K R) := by
  obtain ⟨hxR, hxU⟩ := hx
  refine ⟨⟨x, hxR, rfl⟩, ?_⟩
  rintro ⟨-, hne, z, hz, hzeq⟩
  have hz' : z = x⁻¹ := by
    apply (K.val : K →+* E).injective
    exact hzeq.trans (map_inv₀ K.val x).symm
  exact hxU ⟨hxR, fun h0 => hne (by simp [h0]), hz' ▸ hz⟩

theorem liesOver_unique_of_isVariety [Desingularization.PerfectBaseField k] {W Yi : Model k K} (hWv : IsNormalVariety W) (hYW : Yi ⊆ W) {B : Subalgebra k E}
    {Q : Ideal B} (hQ : Q.IsPrime) {R R' : Subalgebra k K} (hR : R ∈ Yi) (hR' : R' ∈ Yi)
    (h1 : LiesOverPoint K B Q R) (h2 : LiesOverPoint K B Q R') : R = R' := by
  let S : Subalgebra k K := (locE B Q).comap (K.val : K →ₐ[k] E)
  have hL : IsLocalSubalgebra (locE B Q) := Localizations.isLocalSubalgebra_localizationAt hQ
  have hSl : IsLocalSubalgebra S := by
    intro x hx
    have hx' : K.val x ∈ locE B Q := (Subalgebra.mem_comap _ _ _).1 hx
    rcases hL _ hx' with hU | hU
    · obtain ⟨-, hU0, hUi⟩ := hU
      left
      refine ⟨hx, fun h0 => hU0 (by simp [h0]), (Subalgebra.mem_comap _ _ _).2 ?_⟩
      rw [map_inv₀]; exact hUi
    · obtain ⟨hU1, hU0, hUi⟩ := hU
      right
      have e : K.val (1 - x) = 1 - K.val x := by simp
      refine ⟨(Subalgebra.mem_comap _ _ _).2 (e ▸ hU1), fun h0 => hU0 (by rw [← e, h0, map_zero]),
        (Subalgebra.mem_comap _ _ _).2 ?_⟩
      rw [map_inv₀, e]; exact hUi
  have hd : ∀ {R₁ : Subalgebra k K}, LiesOverPoint K B Q R₁ → Dominates S R₁ := by
    intro R₁ h
    refine ⟨fun y hy => (Subalgebra.mem_comap _ _ _).2 (h.1 ⟨y, hy, rfl⟩), fun y hy => ?_⟩
    obtain ⟨hyE, hyU⟩ := h.2 (mem_nonUnits_toE_of_mem_nonUnits K hy)
    refine ⟨(Subalgebra.mem_comap _ _ _).2 hyE, ?_⟩
    rintro ⟨-, h0, hinv⟩
    refine hyU ⟨hyE, fun h' => h0 (by exact_mod_cast h'), ?_⟩
    have := (Subalgebra.mem_comap _ _ _).1 hinv
    rwa [map_inv₀] at this
  exact (ChartProperties.normalVarietyProperties k).dom_eq hWv (hYW hR) (hYW hR') hSl (hd h1) (hd h2)

end Help

section Help2

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_prime_locE_le_of_isValuationSubalgebra [Desingularization.PerfectBaseField k] {B O : Subalgebra k E} (hO : IsValuationSubalgebra O) (hBO : B ≤ O) :
    ∃ Q : Ideal B, Q.IsPrime ∧ locE B Q ≤ O := by
  have : IsLocalRing O := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 ((ChartProperties.subalgebraSpectrumProperties k).val hO).1
  let φ : B →+* O := (Subalgebra.inclusion hBO).toRingHom
  refine ⟨(IsLocalRing.maximalIdeal O).comap φ, Ideal.comap_isPrime φ (IsLocalRing.maximalIdeal O), ?_⟩
  unfold locE localizationAt
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hBO hx
  · have hu : IsUnit (φ b) := by
      by_contra h
      exact hb ((IsLocalRing.mem_maximalIdeal _).2 h)
    have hU := ((ChartProperties.subalgebraSpectrumProperties k).isU_iff (φ b)).2 hu
    obtain ⟨-, -, hi⟩ := hU
    exact hi

theorem not_isUnitIn_of_mem_icl_nonUnits [Desingularization.PerfectBaseField k] {Bq : Subalgebra k E} (hL : IsLocalSubalgebra Bq) {I : Set E} (hI : I ⊆ nonUnits Bq) {u : E}
    (hu : u ∈ Desingularization.LogRegularModels.integralClosureIdeal Bq I) : ¬ IsUnitIn Bq u := by
  obtain ⟨O, hOv, hdom⟩ := (ChartProperties.subalgebraSpectrumProperties k).val_ex hL
  have hu' := ((ChartProperties.integralClosureAxioms k).val.1 hu) O hOv hdom.1
  have hOl : IsLocalSubalgebra O := ((ChartProperties.subalgebraSpectrumProperties k).val hOv).1
  have hsub : spanIn O I ⊆ nonUnits O := by
    have := spanIn_subset_spanIn_of_le (A := O) le_rfl (T := I) (T' := nonUnits O) (fun x hx => subset_spanIn _ _ (hdom.2 (hI hx)))
    rwa [(ChartProperties.subalgebraSpectrumProperties k).nonU_add hOl] at this
  rintro ⟨h1, h2, h3⟩
  exact (hsub hu').2 ⟨hdom.1 h1, h2, hdom.1 h3⟩

theorem CoarseIdeal.isUnitIn_pow {R : Subalgebra k E} {x : E} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨pow_mem h1 n, pow_ne_zero n h2, by rw [← inv_pow]; exact pow_mem h3 n⟩

theorem span_pow_subset_nonUnits_locE {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {J : Set E} (hJ : J ⊆ idealSet Q) {N' : ℕ}
    (hN : 0 < N') : (((Submodule.span B J) ^ N' : Submodule B E) : Set E) ⊆ nonUnits (locE B Q) := by
  let Qe : Submodule B E := Submodule.map (Algebra.linearMap B E) Q
  have hM1 : Submodule.span B J ≤ 1 := Submodule.span_le.2 (fun x hx => by
    obtain ⟨q, -, rfl⟩ := hJ hx
    exact Submodule.mem_one.2 ⟨q, rfl⟩)
  have hMQ : Submodule.span B J ≤ Qe := Submodule.span_le.2 (fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hJ hx
    exact Submodule.mem_map.2 ⟨q, hq, rfl⟩)
  obtain ⟨m, rfl⟩ : ∃ m, N' = m + 1 := ⟨N' - 1, by omega⟩
  have hle : Submodule.span B J ^ (m + 1) ≤ Qe := by
    rw [pow_succ']
    calc Submodule.span B J * Submodule.span B J ^ m ≤ Qe * 1 := mul_le_mul' hMQ (pow_le_one' hM1 m)
      _ = Qe := mul_one _
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (hle hx)
  exact IntegralClosureProperties.mem_nonUnits_localization_of_mem hQ hq

theorem span_pow_subset_span_pow_of_le {B B' : Subalgebra k E} (h : B ≤ B') (J : Set E) (n : ℕ) :
    (((Submodule.span B J) ^ n : Submodule B E) : Set E) ⊆ (((Submodule.span B' J) ^ n : Submodule B' E) : Set E) := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx ⊢
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
    exact Submodule.mem_one.2 ⟨⟨y, h y.2⟩, rfl⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on (C := fun z => z ∈ ((Submodule.span B' J ^ n * Submodule.span B' J :
      Submodule B' E) : Set E)) hx ?_ ?_
    · intro m hm y hy
      have hy' : y ∈ spanIn B' J := spanIn_subset_spanIn_of_le h (subset_spanIn B' J) hy
      exact Submodule.mul_mem_mul (ih hm) hy'
    · intro x y hx hy
      exact add_mem hx hy

end Help2

theorem coarseIdealExists_of_localCoarseIdealExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hL : LocalCoarseIdealExists Good) (hI : PullbackIdealQuasiCoherent Good) (hEt : EtaleChartPrimesLieOverPoints Good) : CoarseIdealExists Good := by
  intro hk h0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hsys hW v hmax hfin j e hj hjZ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨N', c, hcI, hN', hloc⟩ := hL hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW v hmax hfin j e hj hjZ
  have hIc := hI hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW c hcI
  have hEc := hEt hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW
  obtain ⟨W, hWm, hYW⟩ := hW
  have hWv : IsNormalVariety W := by
    obtain ⟨J, hJ, -, hWJ, -⟩ := hWm
    rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hCP.2.1 hJ).1
  have hYo : IsOpenSubspace Yi Yi := ⟨subset_rfl, hYW.2⟩
  have hIcl : IntegralClosureProperties k := ChartProperties.integralClosureAxioms k
  refine ⟨N', c, hcI, hN', ?_, ?_, ?_⟩
  rotate_left 2
  · intro a Q hQ R hR hlo
    have hl := hloc (sys.chart K a) (Or.inr ⟨a, rfl⟩) Q hQ R hR hlo
    refine ⟨fun f hf => ?_, fun F hF => ?_⟩
    · have h1 : (f : E) ∈ Desingularization.LogRegularModels.integralClosureIdeal (locE (sys.chart K a) Q) (idealStalkE K c R) := hIcl.span.2.2.1 (subset_spanIn _ _ ⟨f, hf, rfl⟩)
      rw [hl] at h1
      refine hIcl.mono le_rfl ?_ h1
      intro x hx
      exact hIcl.span.2.2.1 (subset_spanIn _ _ (span_pow_subset_span_pow_of_le (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ _) _ N' hx))
    · have h1 : F ^ N' ∈ Desingularization.LogRegularModels.integralClosureIdeal (locE (sys.chart K a) Q)
          (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E) :=
        hIcl.span.2.2.1 (subset_spanIn _ _ (Submodule.pow_mem_pow _ (Submodule.subset_span hF) N'))
      rw [← hl] at h1
      exact h1
  · intro B hB hBs
    ext y
    constructor
    · rintro ⟨hy, hyB⟩
      refine ⟨hIcl.val.2 (fun O hO hBO => ?_), hyB⟩
      obtain ⟨Q, hQ, hQO⟩ := exists_prime_locE_le_of_isValuationSubalgebra hO hBO
      obtain ⟨R, hR, hlo⟩ := hEc B hB Q hQ
      have hl := hloc B (Or.inl ⟨hB, hBs⟩) Q hQ R hR hlo
      have hyO := (hIcl.val.1 hy) O hO hBO
      have hX : idealOnChart K Yi c B ⊆ spanIn O (idealStalkE K c R) := by
        intro x hx
        have hx2 := hx.2 Q hQ
        refine spanIn_subset_spanIn_of_le hQO ?_ hx2
        rintro _ ⟨f, ⟨R', hR', hlo', hf⟩, rfl⟩
        have e' : R' = R := liesOver_unique_of_isVariety K hWv hYW.1 hQ hR' hR hlo' hlo
        subst e'
        exact subset_spanIn _ _ ⟨f, hf, rfl⟩
      have h2 : idealStalkE K c R ⊆ spanIn O (((Submodule.span B (j B)) ^ N' : Submodule B E) : Set E) := by
        intro x hx
        have hx' : x ∈ Desingularization.LogRegularModels.integralClosureIdeal (locE B Q) (idealStalkE K c R) := hIcl.span.2.2.1 (subset_spanIn _ _ hx)
        rw [hl] at hx'
        exact (hIcl.val.1 hx') O hO hQO
      exact spanIn_subset_spanIn_of_le le_rfl h2 (spanIn_subset_spanIn_of_le le_rfl hX hyO)
    · rintro ⟨hy, hyB⟩
      refine ⟨hIcl.val.2 (fun O hO hBO => ?_), hyB⟩
      obtain ⟨Q, hQ, hQO⟩ := exists_prime_locE_le_of_isValuationSubalgebra hO hBO
      obtain ⟨R, hR, hlo⟩ := hEc B hB Q hQ
      have hl := hloc B (Or.inl ⟨hB, hBs⟩) Q hQ R hR hlo
      have hyO := (hIcl.val.1 hy) O hO hBO
      have h2 : (((Submodule.span B (j B)) ^ N' : Submodule B E) : Set E) ⊆ spanIn O (idealStalkE K c R) := by
        intro x hx
        have hx' : x ∈ Desingularization.LogRegularModels.integralClosureIdeal (locE B Q) (((Submodule.span B (j B)) ^ N' : Submodule B E) : Set E) :=
          hIcl.span.2.2.1 (subset_spanIn _ _ hx)
        rw [← hl] at hx'
        exact (hIcl.val.1 hx') O hO hQO
      have h3 : idealStalkE K c R ⊆ spanIn O (idealOnChart K Yi c B) := fun x hx =>
        spanIn_subset_spanIn_of_le hQO (subset_spanIn O _) (hIc B hB Q hQ R hR hlo hx)
      exact spanIn_subset_spanIn_of_le le_rfl h3 (spanIn_subset_spanIn_of_le le_rfl h2 hyO)
  · intro R hR
    constructor
    · intro h1
      obtain ⟨a, Q, hQ, hlo⟩ := hsys.2.1.2 R hR
      refine ⟨a, Q, hQ, hlo, ?_⟩
      have hl := hloc (sys.chart K a) (Or.inr ⟨a, rfl⟩) Q hQ R hR hlo
      have hcN : idealStalkE K c R ⊆ nonUnits (locE (sys.chart K a) Q) := by
        rintro _ ⟨f, hf, rfl⟩
        have hfR : f ∈ R := subset_of_isIdealSheaf hYo hcI hR hf
        have hfN : f ∈ nonUnits R := by
          refine ⟨hfR, fun hfU => h1 ?_⟩
          obtain ⟨A, hA, hRA, hAY⟩ := hYo.2 R hR
          obtain ⟨S, -, -, -, hS⟩ := hcI A hA hAY
          have hSR := hS R hRA
          rw [hSR] at hf ⊢
          exact one_mem_spanIn_of_isUnitIn_mem hfU hf
        exact hlo.2 (mem_nonUnits_toE_of_mem_nonUnits K hfN)
      obtain ⟨w, N, -, -, -, -, hJs⟩ := hj.2
      obtain ⟨Js, -, -, hjeq⟩ := hJs a
      intro x hx
      have hxB : x ∈ sys.chart K a := by
        rw [hjeq] at hx
        have hmem : ∀ m, (sys.datum a).π m ∈ sys.chart K a := fun m =>
          self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self m))
        exact ChartGradings.spanIn_subset_of_subset (fun z hz => by obtain ⟨m, -, rfl⟩ := hz; exact hmem m) hx
      by_contra hxQ
      have hxQ' : (⟨x, hxB⟩ : sys.chart K a) ∉ Q := fun h => hxQ ⟨_, h, rfl⟩
      have hxU : IsUnitIn (locE (sys.chart K a) Q) x := isUnitIn_localizationAt hxQ'
      have hpow : x ^ N' ∈ Desingularization.LogRegularModels.integralClosureIdeal (locE (sys.chart K a) Q) (idealStalkE K c R) := by
        rw [hl]
        exact hIcl.span.2.2.1 (subset_spanIn _ _ (Submodule.pow_mem_pow _ (Submodule.subset_span hx) N'))
      exact not_isUnitIn_of_mem_icl_nonUnits (Localizations.isLocalSubalgebra_localizationAt hQ) hcN hpow (CoarseIdeal.isUnitIn_pow hxU N')
    · rintro ⟨a, Q, hQ, hlo, hjQ⟩ h1
      have hl := hloc (sys.chart K a) (Or.inr ⟨a, rfl⟩) Q hQ R hR hlo
      have h1' : (1 : E) ∈ Desingularization.LogRegularModels.integralClosureIdeal (locE (sys.chart K a) Q) (idealStalkE K c R) :=
        hIcl.span.2.2.1 (subset_spanIn _ _ ⟨1, h1, by simp⟩)
      rw [hl] at h1'
      exact not_isUnitIn_of_mem_icl_nonUnits (Localizations.isLocalSubalgebra_localizationAt hQ) (span_pow_subset_nonUnits_locE hQ hjQ hN') h1'
        ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

end Foliation.AllRanks.Global.Stages

end
