import Foliation.AllRanks.Global.Stages.DerivationsAlongEtaleMaps

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleChartTransfer

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep Stages EtaleChartTransfer

set_option linter.style.haveILetI false

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def TangentGeneratedAlongEtale (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS →
    ∀ B, IsEtaleChart K CS.toChartFamily B → ∀ θ ∈ foliationLogTangent K F X π B, ∀ (c : CS.ι) (σ : E ≃ₐ[K] E)
      (P : Ideal (fibreProductNormalization K B (CS.chart c) σ)), P.IsPrime →
      ∃ g ∈ fibreProductNormalization K B (CS.chart c) σ, g ∉ idealSet P ∧ ∃ (m : ℕ) (f : Fin m → E) (η : Fin m → Derivation k E E),
        (∀ l, f l ∈ awayE (fibreProductNormalization K B (CS.chart c) σ) g) ∧ (∀ l, η l ∈ foliationLogTangent K F X π (CS.chart c)) ∧
        ∀ x, θ x = ∑ l, f l * σ (η l (σ.symm x))

def IdealPullbackQuasiCoherent (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS →
    ∀ B, IsEtaleChart K CS.toChartFamily B → ∀ Bi : Subalgebra k E, B ≤ Bi → ∀ Q : Ideal Bi, Q.IsPrime →
      ∀ R ∈ X, LiesOverPoint K Bi Q R → ∀ r ∈ π R, ((r : K) : E) ∈ spanIn (locE Bi Q) (idealOnChart K X π B)

section Lemmas

variable (K : IntermediateField k E)

theorem baseChart_le_stageChart {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} (hP : P.IsPresentation K F X π) {Yi : Model k K} {sys : StageSystem K CS n}
    (hsys : sys.IsStageSystem K P F X π Yi) (a : sys.ι) : CS.chart (sys.pair a) ≤ sys.chart K a := by
  intro y hy
  have hst := hsys.1 a
  letI := algebraOfLe (P.base_le (sys.pair a))
  have hgen := ((hP (sys.pair a)).1).adjoin_eq_top
  have hmem : (⟨y, hy⟩ : CS.chart (sys.pair a)) ∈
      Algebra.adjoin (CS.admissibleCover (sys.pair a)) (Set.range (P.generators (sys.pair a))) := by rw [hgen]; trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨f, hf⟩ := hmem
  have h := congrArg (fun g => g f) hst.2.2.2.2.2.1
  simp only [RingHom.comp_apply] at h
  apply self_le_normE
  refine Algebra.subset_adjoin ⟨(sys.datum a).σ0 f, h.trans ?_⟩
  exact congrArg Subtype.val hf

theorem exists_baseChart_stabilizing {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} (hP : P.IsPresentation K F X π) {Y : Model k K} {S : ResolutionSequence k E K}
    {sys : ℕ → StageSystem K CS n} (hch : IsStageChain K P F X π Y S sys) (hcons : DerivationsPreserveConstructedCharts K F X π S sys) :
    ∀ i ≤ S.length, ∀ C : Subalgebra k E, (∃ c' : (S.charts i).ι, (S.charts i).chart c' = C) →
      ∃ c : CS.ι, CS.chart c ≤ C ∧ ∀ η ∈ foliationLogTangent K F X π (CS.chart c),
        (∀ b ∈ C, η b ∈ C) ∧ (i < S.length → ∀ x ∈ S.center i C, η x ∈ S.center i C) := by
  intro i hi C hC
  obtain ⟨-, hCS0, hinit, hsys, hCSi, -⟩ := hch
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [hCS0] at hC
    obtain ⟨c', rfl⟩ := hC
    obtain ⟨a, ha⟩ := hinit.2 c'
    refine ⟨c', le_rfl, fun η hη => ⟨hη.2.1, fun hl x hx => ?_⟩⟩
    have h := (hcons 0 (Nat.zero_le _) a η (by rw [ha]; exact hη)).2 hl
    rw [hinit.1 a, ha] at h
    exact h x hx
  · rw [hCSi i hpos hi] at hC
    obtain ⟨a, rfl⟩ := hC
    exact ⟨(sys i).pair a, baseChart_le_stageChart K hP (hsys i hi) a, fun η hη => hcons i hi a η hη⟩

omit K in

theorem dominates_locE_comap {B Bi : Subalgebra k E} (hBB : B ≤ Bi) {Q : Ideal Bi} (hQ : Q.IsPrime) :
    Dominates (locE Bi Q) (locE B (Q.comap (Subalgebra.inclusion hBB))) := by
  have hP : (Q.comap (Subalgebra.inclusion hBB)).IsPrime := Ideal.comap_isPrime _ _
  have hQQ : ∀ b : B, b ∉ Q.comap (Subalgebra.inclusion hBB) → (⟨b, hBB b.2⟩ : Bi) ∉ Q := fun b hb => hb
  have hle := locE_mono_of_prime_trace hBB hQQ
  refine ⟨hle, fun x hx => ⟨hle hx.1, fun hU => ?_⟩⟩
  obtain ⟨a, s, hs, hxas⟩ := (mem_localizationAt_iff hP).1 hx.1
  by_cases ha : a ∈ Q.comap (Subalgebra.inclusion hBB)
  · exact not_isUnitIn_localizationAt_div_of_mem_prime hQ (a := ⟨a, hBB a.2⟩) (b := ⟨s, hBB s.2⟩) ha (hQQ s hs) hxas hU
  · apply hx.2
    rw [hxas]
    exact Localizations.isUnitIn_div_localizationAt hP ha hs

omit K in
theorem spanIn_mono {A A' : Subalgebra k E} (hA : A ≤ A') {S S' : Set E} (hS : S ⊆ S') :
    spanIn A S ⊆ spanIn A' S' := by
  intro x hx
  have hx' : x ∈ Submodule.span A S := hx
  show x ∈ Submodule.span A' S'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact (Submodule.span A' S').zero_mem
  | add a b _ _ ha hb => exact (Submodule.span A' S').add_mem ha hb
  | smul c a _ ha =>
    have e1 : c • a = (⟨c, hA c.2⟩ : A') • a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e1]; exact Submodule.smul_mem _ _ ha

omit K in
theorem sum_mul_mem_idealSet {B : Subalgebra k E} (I : Ideal B) {m : ℕ} (c w : Fin m → E) (hc : ∀ l, c l ∈ B)
    (hw : ∀ l, w l ∈ idealSet I) : ∑ l, c l * w l ∈ idealSet I := by
  refine Finset.sum_induction _ (· ∈ idealSet I) ?_ ⟨0, I.zero_mem, rfl⟩ ?_
  · rintro a b ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
    exact ⟨a' + b', I.add_mem ha' hb', rfl⟩
  · intro l _
    obtain ⟨w', hw', hwe⟩ := hw l
    refine ⟨⟨c l, hc l⟩ * w', I.mul_mem_left _ hw', ?_⟩
    rw [Subalgebra.coe_mul, hwe]

end Lemmas

theorem tangentStableOnEtaleCharts_of_tangentGenerated_of_idealPullback (Good : CoverGoodness k E) (hLoc : TangentGeneratedAlongEtale Good) (hIdl : IdealPullbackQuasiCoherent Good) : TangentStableOnEtaleCharts Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hcons
  haveI : CharZero k := hk0
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  intro B hB θ hθ i hi Bi hBi hBBi
  have hCS0 : S.charts 0 = CS.toChartFamily := hch.2.1
  have hB0 : IsEtaleChart K CS.toChartFamily B := hCS0 ▸ hB
  have hstab := exists_baseChart_stabilizing K hP hch hcons

  have hloc : ∀ Q : Ideal Bi, Q.IsPrime → ∀ b ∈ Bi, θ b ∈ locE Bi Q := by
    intro Q hQ b hb
    obtain ⟨c', σ', B'', Q'', hQ'', hBiB, hσC, hB''n, hcap, hetBi, hetC⟩ := hBi.2.2 Q hQ
    obtain ⟨c, hcC, hηC⟩ := hstab i hi _ ⟨c', rfl⟩
    have hfib : fibreProductNormalization K B (CS.chart c) σ' ≤ B'' :=
      normE_le_of_isNormalDomE (Algebra.adjoin_le (Set.union_subset (fun x hx => hBiB (hBBi hx))
        (fun x hx => hσC (Subalgebra.map_mono hcC hx)))) hB''n
    let Pf : Ideal (fibreProductNormalization K B (CS.chart c) σ') := Q''.comap (Subalgebra.inclusion hfib)
    have hPf : Pf.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨g, hgf, hgP, m, f, η, hf, hη, hθeq⟩ :=
      hLoc hk hk0 hE K hKE F X π V Y CS hcov B hB0 θ hθ c σ' Pf hPf
    have hgQ : (⟨g, hfib hgf⟩ : B'') ∉ Q'' := fun h => hgP ⟨⟨g, hgf⟩, h, rfl⟩
    have hfL : ∀ l, f l ∈ locE B'' Q'' := fun l =>
      awayE_le_locE (hfib hgf) hgQ (InitialCharts.awayE_le_awayE_of_le hfib g (hf l))
    obtain ⟨-, g', hg'B, hg'Q, hg'et⟩ := hetC
    have hg'Q' : (⟨g', hg'B⟩ : B'') ∉ Q'' := fun h => hg'Q ⟨_, h, rfl⟩
    have hθl : ∀ l, ∀ y ∈ awayE B'' g', EtaleChartTransfer.conjDerivation K σ' (η l) y ∈ awayE B'' g' := fun l =>
      derivation_mapsTo_of_isEtaleOver hg'et _ (conjDerivation_mapsTo_autImage K σ' (η l) (hηC (η l) (hη l)).1)
    have hbB : b ∈ awayE B'' g' := subalgebra_le_awayE B'' g' (hBiB hb)
    have h'' : θ b ∈ locE B'' Q'' := by
      rw [hθeq b]
      refine Subalgebra.sum_mem _ (fun l _ => (locE B'' Q'').mul_mem (hfL l) ?_)
      exact awayE_le_locE hg'B hg'Q' (hθl l b hbB)
    exact mem_locE_of_mem_fracE_of_isEtaleOverAt hQ hQ'' hBiB hcap hetBi (derivation_mapsTo_fracE_of_algebraic K hKE hBBi hB0.2.1 θ hθ.2.1 b hb) h''
  have hmem : ∀ b ∈ Bi, θ b ∈ Bi := fun b hb => mem_of_forall_mem_locE (fun Q hQ => hloc Q hQ b hb)
  refine ⟨hmem, ?_, ?_⟩
  ·
    rintro f ⟨hfBi, hfQ⟩
    refine ⟨hmem f hfBi, fun Q hQ => ?_⟩
    have h1 : ((fun f : K => (f : E)) '' {f | ∃ R ∈ X, LiesOverPoint K Bi Q R ∧ f ∈ π R}) ⊆
        spanIn (locE Bi Q) (idealOnChart K X π B) := by
      rintro _ ⟨r, ⟨R, hR, hlo, hr⟩, rfl⟩
      exact hIdl hk hk0 hE K hKE F X π V Y CS hcov B hB0 Bi hBBi Q hQ R hR hlo r hr
    have h2 : f ∈ spanIn (locE Bi Q) (idealOnChart K X π B) := Submodule.span_le.2 h1 (hfQ Q hQ)
    have h3 : θ f ∈ spanIn (locE Bi Q) (idealOnChart K X π B) :=
      derivation_mem_spanIn_of_stable (locE Bi Q) (idealOnChart K X π B) θ (derivation_mapsTo_locE hQ θ hmem) hθ.2.2 f h2
    refine Submodule.span_le.2 ?_ h3
    intro g hg
    obtain ⟨-, hgP⟩ := hg
    have hP := Ideal.comap_isPrime (Subalgebra.inclusion hBBi) Q
    refine spanIn_mono (EtaleChartTransfer.dominates_locE_comap hBBi hQ).1 ?_ (hgP _ hP)
    rintro _ ⟨r, ⟨R, hR, hlo, hr⟩, rfl⟩
    exact ⟨r, ⟨R, hR, CentreLocus.dominates_trans (EtaleChartTransfer.dominates_locE_comap hBBi hQ) hlo, hr⟩, rfl⟩
  ·
    intro hil hsy x hx
    have hsy' := hsy
    obtain ⟨c'', σ'', g, hg, hg0, hBieq⟩ := hsy
    have hIO := (hch.2.2.2.2.2 i hil).1
    have hfacts := CentreLocus.resChain_charts_normal_and_frac K hcov hch i hi c''
    have hCet := CentreLocus.isEtaleChart_chart K (S.charts i) c'' hfacts.1 hfacts.2
    have hCsy := isSystemChart_member K (S.charts i) c''
    have hAet := CentreLocus.isEtaleChart_awayE K hCet hg hg0
    have hAsy := isSystemChart_awayE_member K (S.charts i) c'' hg hg0
    have hjA := hIO.2.1.1 _ hCet hCsy g hg hg0
    have hjBi : S.center i Bi = σ'' '' S.center i (awayE ((S.charts i).chart c'') g) := by
      rw [hBieq]; exact hIO.2.2 σ'' _ hAet hAsy
    obtain ⟨I, hI⟩ := (hIO.1 Bi hBi hsy').1
    obtain ⟨c, hcC, hηC⟩ := hstab i hi _ ⟨c'', rfl⟩
    have hfib : fibreProductNormalization K B (CS.chart c) σ'' ≤ Bi := by
      refine normE_le_of_isNormalDomE (Algebra.adjoin_le (Set.union_subset (fun y hy => hBBi hy) ?_)) hBi.1
      intro y hy
      rw [hBieq]
      exact Subalgebra.map_mono (hcC.trans (subalgebra_le_awayE _ g)) hy
    rw [hjBi, hjA] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hterm : ∀ η ∈ foliationLogTangent K F X π (CS.chart c), σ'' (η y) ∈ S.center i Bi := by
      intro η hη
      rw [hjBi, hjA]
      exact ⟨η y, derivation_mem_spanIn_of_stable _ _ η (derivation_mem_awayE_of_preserves _ hg η (hηC η hη).1) ((hηC η hη).2 hil) y hy, rfl⟩
    obtain ⟨z, hz, hze⟩ := exists_mem_ideal_of_local I (θ (σ'' y)) (fun Q hQ => by
      let Pf : Ideal (fibreProductNormalization K B (CS.chart c) σ'') := Q.comap (Subalgebra.inclusion hfib)
      have hPf : Pf.IsPrime := Ideal.comap_isPrime _ _
      obtain ⟨h, hhf, hhP, m, f, η, hf, hη, hθeq⟩ :=
        hLoc hk hk0 hE K hKE F X π V Y CS hcov B hB0 θ hθ c σ'' Pf hPf
      have hhB : h ∈ Bi := hfib hhf
      have hhQ : (⟨h, hhB⟩ : Bi) ∉ Q := fun h' => hhP ⟨⟨h, hhf⟩, h', rfl⟩
      have hh0 : h ≠ 0 := by
        rintro rfl; exact hhQ (by rw [show (⟨0, hhB⟩ : Bi) = 0 from rfl]; exact Q.zero_mem)
      have hrep : ∀ l, ∃ a ∈ Bi, ∃ mm : ℕ, f l = a * h⁻¹ ^ mm := fun l =>
        exists_mul_inv_pow_of_mem_awayE hhB hh0 (InitialCharts.awayE_le_awayE_of_le hfib h (hf l))
      choose a ha mm hamm using hrep
      set M := ∑ l, mm l with hM
      have hmmM : ∀ l, mm l ≤ M := fun l =>
        Finset.single_le_sum (f := mm) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      have hpow : ∀ l, h ^ M * h⁻¹ ^ mm l = h ^ (M - mm l) := by
        intro l
        conv_lhs => rw [← Nat.sub_add_cancel (hmmM l), pow_add]
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hh0, one_pow, mul_one]
      have hsum : h ^ M * θ (σ'' y) = ∑ l, (a l * h ^ (M - mm l)) * σ'' (η l y) := by
        rw [hθeq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [AlgEquiv.symm_apply_apply, hamm l, ← hpow l]
        ring
      have hin : h ^ M * θ (σ'' y) ∈ idealSet I := by
        rw [hsum]
        refine sum_mul_mem_idealSet I _ _ (fun l => Bi.mul_mem (ha l) (Bi.pow_mem hhB _)) (fun l => ?_)
        rw [← hI]; exact hterm (η l) (hη l)
      obtain ⟨w, hw, hwe⟩ := hin
      refine ⟨⟨h, hhB⟩ ^ M, fun hmQ => hhQ (hQ.mem_of_pow_mem M hmQ), w, hw, ?_⟩
      rw [SubmonoidClass.coe_pow]
      exact hwe.symm)
    rw [hI]
    exact ⟨z, hz, hze.symm⟩

end Foliation.AllRanks.Global.Stages.EtaleChartTransfer
