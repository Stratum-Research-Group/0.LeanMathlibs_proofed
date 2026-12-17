import Foliation.AllRanks.Global.Stages.LyingOverAndGaloisTranslates
import Foliation.AllRanks.Global.Stages.DominationOfLocalRings

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CentreLocus

open Desingularization.LogRegularModels Compat.Torification Resolution Stages Statement.RationalCharts

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isUnitIn_toE_of_isUnitIn {R : Subalgebra k K} {y : K} (h : IsUnitIn R y) : IsUnitIn (Statement.mapToExtension K R) ((y : K) : E) :=
  ⟨⟨y, h.1, rfl⟩, (map_ne_zero K.val).2 h.2.1, ⟨y⁻¹, h.2.2, map_inv₀ K.val y⟩⟩

theorem dominates_toE {R R₁ : Subalgebra k K} (h : Dominates R R₁) : Dominates (Statement.mapToExtension K R) (Statement.mapToExtension K R₁) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hnu⟩
  have : y ∈ nonUnits R₁ := ⟨hy, fun hU => hnu (isUnitIn_toE_of_isUnitIn K hU)⟩
  exact CentreLocus.nonUnits_toE_of_nonUnits K (h.2 this)

omit K in
theorem dominates_trans {A B C : Subalgebra k E} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem liesOver_of_dominates {B : Subalgebra k E} {Q : Ideal B} {R R₁ : Subalgebra k K} (hl : LiesOverPoint K B Q R)
    (h : Dominates R R₁) : LiesOverPoint K B Q R₁ :=
  dominates_trans hl (dominates_toE K h)

theorem resChain_charts_normal_and_frac {Good : CoverGoodness k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    {V Y : Model k K} {CS : ChartSystem k E K}
    (hcov : IsCoveredPair K Good F X π V Y CS) {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {S : ResolutionSequence k E K}
    {sys : ℕ → StageSystem K CS n} (hS : IsStageChain K P F X π Y S sys) :
    ∀ i ≤ S.length, ∀ c, IsNormalDomE ((S.charts i).chart c) ∧ ∀ a : K, (a : E) ∈ fracE ((S.charts i).chart c) := by
  obtain ⟨-, hCS0, -, -, -, hstep⟩ := hS
  intro i hi
  cases i with
  | zero =>
    rw [hCS0]
    intro c
    obtain ⟨hbase, -, hadm, -, -, hAB, hBn, -⟩ := hcov.2.2.2.2.2.2.2.2.1 c
    refine ⟨hBn, fun a => ?_⟩
    obtain ⟨x, hx, y, hy, hy0, hxy⟩ := hbase.2.1 a
    have hxE : ((x : K) : E) ∈ CS.chart c := hAB (hadm.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
    have hyE : ((y : K) : E) ∈ CS.chart c := hAB (hadm.1 (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩))
    refine ⟨(x : E), hxE, (y : E), hyE, (map_ne_zero K.val).2 hy0, ?_⟩
    rw [hxy]
    exact map_div₀ K.val x y
  | succ m =>
    intro c
    obtain ⟨-, hroot, -⟩ := hstep m (by omega)
    obtain ⟨B0, hB0, hB0s, ph, hph, hph0, s, hs, heq⟩ := hroot.2.1 c
    have h := hroot.2.2 B0 hB0 hB0s ph hph hph0 s hs
    rw [heq]
    exact ⟨h.1, h.2.1⟩

theorem mem_idealSet_of_mem_spanIn_locE {C : Subalgebra k E} {P : Ideal C} (hP : P.IsPrime) {S : Set E} (hS : S ⊆ idealSet P) {x : E}
    (hxC : x ∈ C) (hx : x ∈ spanIn (locE C P) S) : x ∈ idealSet P := by
  have h1 : (1 : C) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have key : ∀ y ∈ Submodule.span (locE C P) S, ∃ w : C, w ∉ P ∧ ∃ z : C, z ∈ P ∧ (w : E) * y = (z : E) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hS hy
      exact ⟨1, h1, z, hz, by simp⟩
    | zero => exact ⟨1, h1, 0, P.zero_mem, by simp⟩
    | add y y' _ _ ih ih' =>
      obtain ⟨w, hw, z, hz, he⟩ := ih
      obtain ⟨w', hw', z', hz', he'⟩ := ih'
      refine ⟨w * w', fun h => (hP.mem_or_mem h).elim hw hw', w' * z + w * z',
        P.add_mem (P.mul_mem_left _ hz) (P.mul_mem_left _ hz'), ?_⟩
      push_cast
      linear_combination (w' : E) * he + (w : E) * he'
    | smul r y _ ih =>
      obtain ⟨w, hw, z, hz, he⟩ := ih
      obtain ⟨a, b, hb, hr⟩ := exists_eq_div_of_mem_locE C P hP r.2
      have hb0 : (b : E) ≠ 0 := fun h0 => hb (by
        have : b = 0 := Subtype.ext h0
        rw [this]; exact P.zero_mem)
      refine ⟨b * w, fun h => (hP.mem_or_mem h).elim hb hw, a * z, P.mul_mem_left _ hz, ?_⟩
      rw [Subalgebra.smul_def, hr]
      push_cast
      rw [← he, smul_eq_mul]
      field_simp
      try ring
  obtain ⟨w, hw, z, hz, he⟩ := key x hx
  have hwx : (w * ⟨x, hxC⟩ : C) ∈ P := by
    have : (w * ⟨x, hxC⟩ : C) = z := Subtype.ext (by push_cast; exact he)
    rw [this]; exact hz
  exact ⟨⟨x, hxC⟩, (hP.mem_or_mem hwx).resolve_left hw, rfl⟩

end Foliation.AllRanks.Global.Stages.CentreLocus

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Statement.RationalCharts CentreLocus

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem chainCentersOverNonEtaleLocus_holds (Good : CoverGoodness k E) : ChainCentersOverNonEtaleLocus Good := by
  intro hk _ _ K _ F X π V Y CS hcov ρ n P hP S sys hS
  have hsame := sameCharts_of_isStageChain K hS
  have hfacts := resChain_charts_normal_and_frac K hcov hS
  obtain ⟨hY0, -, -, hsys, -, hstep⟩ := hS
  refine ⟨?_, ?_⟩
  · intro i hi B hB hBs Q hQ hjQ R₀ hR₀ hl
    obtain ⟨hIO, -, -, v, hmax, hnf, hd⟩ := hstep i hi
    have hB0 := hB
    obtain ⟨hBn, hBK, hBQ⟩ := hB
    obtain ⟨c, σ, B'', Q'', hQ''p, hBB'', hσ, hB''n, htr, het1, het2⟩ := hBQ Q hQ
    obtain ⟨a, ha⟩ := (hsame i (le_of_lt hi)).1 c
    have hDc : (sys i).chart K a = (S.charts i).chart c := ha
    have hfc := hfacts i (le_of_lt hi) c
    have hBc_et : IsEtaleChart K (S.charts i) ((S.charts i).chart c) := isEtaleChart_chart K _ c hfc.1 hfc.2
    have hσBc_et : IsEtaleChart K (S.charts i) (autImage K σ ((S.charts i).chart c)) := isEtaleChart_autImage_chart K _ c hfc.1 hfc.2 σ
    obtain ⟨C, PC, hPCp, hB''C, hCn, hPCtr, hBC, hσC⟩ := exists_common_etale_neighbourhood hQ''p hB''n het1 het2
    have hCK : ∀ a : K, (a : E) ∈ fracE C := fun a => fracE_mono (hBB''.trans hB''C) (hBK a)
    have hC_et : IsEtaleChart K (S.charts i) C := CentreLocus.isEtaleChart_of_isEtaleOver K _ c σ hCn hCK hσC
    have hPC_B : idealSet PC ∩ (B : Set E) = idealSet Q := inter_inter_eq_of_le hBB'' _ _ _ hPCtr htr

    have hBcs : IsSystemChart K (S.charts i) ((S.charts i).chart c) := isSystemChart_member K _ c
    have hσBcs : IsSystemChart K (S.charts i) (autImage K σ ((S.charts i).chart c)) := hBcs.autImage K σ
    have hglue := hIO.2.1.2 B _ hB0 hσBc_et hBs hσBcs C PC hPCp hCn (isEtaleOverAt_of_isEtaleOver hPCp hBC)
      (isEtaleOverAt_of_isEtaleOver hPCp hσC)
    have hjσ := hIO.2.2 σ _ hBc_et hBcs
    have hjBc_sub : S.center i ((S.charts i).chart c) ⊆ ((S.charts i).chart c : Set E) := by
      obtain ⟨⟨I, hI⟩, -⟩ := hIO.1 _ hBc_et hBcs
      rw [hI]
      exact idealSet_subset I
    have hjB : S.center i B ⊆ idealSet PC := by
      intro x hx
      have h1 := hjQ hx
      rw [← hPC_B] at h1
      exact h1.1
    have hσj : ∀ x ∈ S.center i ((S.charts i).chart c), σ x ∈ idealSet PC := by
      intro x hx
      have h1 : σ x ∈ spanIn (locE C PC) (S.center i (autImage K σ ((S.charts i).chart c))) :=
        Submodule.subset_span (by rw [hjσ]; exact ⟨x, hx, rfl⟩)
      rw [← hglue] at h1
      exact mem_idealSet_of_mem_spanIn_locE hPCp hjB (hσC.1 (CentreLocus.apply_mem_autImage K (hjBc_sub hx))) h1
    rw [← hDc] at hσC hσj hjBc_sub

    let φ : (sys i).chart K a →+* C :=
      { toFun := fun x => ⟨σ x, hσC.1 (CentreLocus.apply_mem_autImage K x.2)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    let Qa : Ideal ((sys i).chart K a) := PC.comap φ
    have hQap : Qa.IsPrime := Ideal.IsPrime.comap φ
    have hQa_mem : ∀ x : E, x ∈ idealSet Qa ↔ x ∈ (sys i).chart K a ∧ σ x ∈ idealSet PC := by
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, ⟨φ y, hy, rfl⟩⟩
      · rintro ⟨hx, hσx⟩
        obtain ⟨hσxC, hm⟩ := CentreLocus.mem_idealSet_iff.1 hσx
        exact ⟨⟨x, hx⟩, (show φ ⟨x, hx⟩ ∈ PC from hm), rfl⟩
    have hjQa : S.center i ((sys i).chart K a) ⊆ idealSet Qa := fun x hx => (hQa_mem x).2 ⟨hjBc_sub hx, hσj x hx⟩

    have hπmem : ∀ m, ((sys i).datum a).π m ∈ (sys i).chart K a := fun m =>
      self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self m))
    let ψ : ((sys i).datum a).M →+* (sys i).chart K a := ((sys i).datum a).π.codRestrict ((sys i).chart K a) hπmem
    let q : Ideal ((sys i).datum a).M := Qa.comap ψ
    have hqp : q.IsPrime := Ideal.IsPrime.comap ψ
    have hq_mem : ∀ m, m ∈ q ↔ ((sys i).datum a).π m ∈ idealSet Qa := by
      intro m
      constructor
      · intro h; exact ⟨ψ m, h, rfl⟩
      · intro h
        obtain ⟨_, h'⟩ := CentreLocus.mem_idealSet_iff.1 h
        exact h'
    have hker : RingHom.ker ((sys i).datum a).π ≤ q := by
      intro m hm
      rw [hq_mem, RingHom.mem_ker.1 hm]
      exact CentreLocus.zero_mem_idealSet Qa

    have hunf : ¬ IsFinishedValue n (((sys i).datum a).Δ.invariantAt q) := by
      intro hF
      obtain ⟨w, N, -, -, -, hJs⟩ := hd.2.1
      obtain ⟨Js, -, hJP, hjeq⟩ := hJs a
      have hle := hmax.2 a q hqp hker
      have hnot : ¬ (((sys i).datum a).Δ.ideal ≤ q ∧ InvariantLexLt v (((sys i).datum a).Δ.invariantAt q)) := by
        rintro ⟨-, hlt⟩
        rcases hle with h | h
        · rw [h] at hlt; exact invariantLexLt_irrefl v hlt
        · exact invariantLexLt_irrefl _ (invariantLexLt_trans h hlt)
      by_cases hcase : ((sys i).datum a).Δ.ideal ≤ q ∧ ((sys i).datum a).Δ.invariantAt q = v
      · rw [hcase.2] at hF; exact hnf hF
      · have hT := (hJP q hqp hnot).2 hcase
        obtain ⟨m, hm, hmq⟩ := SetLike.not_le_iff_exists.1 (hT N)
        apply hmq
        rw [hq_mem]
        apply hjQa
        rw [hjeq]
        exact mem_spanIn_of_mem ⟨m, hm, rfl⟩

    have hst := (hsys i (le_of_lt hi)).1 a
    have hcomp := hst.2.2.2.2.2.1
    letI := algebraOfLe (P.base_le ((sys i).pair a))
    have hgen := (hP ((sys i).pair a)).1.adjoin_eq_top
    have hev : ∀ f : MvPolynomial (Fin n) (CS.admissibleCover ((sys i).pair a)),
        ((sys i).datum a).π (((sys i).datum a).σ0 f) =
          ((MvPolynomial.aeval (P.generators ((sys i).pair a)) f : CS.chart ((sys i).pair a)) : E) := by
      intro f
      have := RingHom.congr_fun hcomp f
      simpa using this
    have hB0le : CS.chart ((sys i).pair a) ≤ (sys i).chart K a := by
      intro x hx
      have hmem : (⟨x, hx⟩ : CS.chart ((sys i).pair a)) ∈ (MvPolynomial.aeval (R := CS.admissibleCover ((sys i).pair a)) (P.generators ((sys i).pair a))).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval, hgen]; trivial
      obtain ⟨f, hf⟩ := hmem
      have hx' : ((MvPolynomial.aeval (R := CS.admissibleCover ((sys i).pair a)) (P.generators ((sys i).pair a)) f :
          CS.chart ((sys i).pair a)) : E) = x := congrArg Subtype.val hf
      rw [← hx', ← hev f]
      exact hπmem _
    let Q0 : Ideal (CS.chart ((sys i).pair a)) := Qa.comap (Subalgebra.inclusion hB0le)
    have hQ0p : Q0.IsPrime := Ideal.IsPrime.comap _
    have hiff : ∀ f : MvPolynomial (Fin n) (CS.admissibleCover ((sys i).pair a)),
        ((sys i).datum a).σ0 f ∈ q ↔
          ((MvPolynomial.aeval (P.generators ((sys i).pair a)) f : CS.chart ((sys i).pair a)) : E) ∈ idealSet Q0 := by
      intro f
      rw [idealSet_comap, hq_mem, hev f]
      exact ⟨fun h => ⟨h, Subtype.prop _⟩, fun h => h.1⟩
    have hnotEt : ¬ IsEtaleOverAt (CS.admissibleCover ((sys i).pair a)) (CS.chart ((sys i).pair a)) (idealSet Q0) := fun het =>
      hunf ((hsys i (le_of_lt hi)).2.2.2.2.2.2.2.1 a q hqp hker ⟨Q0, hQ0p, het, hiff⟩)

    have hlC : LiesOverPoint K C PC R₀ := liesOver_of_le_of_trace K (hBB''.trans hB''C) hPCp hPC_B hl
    obtain ⟨R', hR'Y, hl0⟩ := hcov.2.2.2.2.2.2.2.2.2.1.1 ((sys i).pair a) Q0 hQ0p
    have hla : LiesOverPoint K ((sys i).chart K a) Qa R' :=
      liesOver_of_le_of_trace K hB0le hQap (idealSet_comap hB0le Qa).symm hl0
    let Qσ : Ideal (autImage K σ ((sys i).chart K a)) := PC.comap (Subalgebra.inclusion hσC.1)
    have hQσp : Qσ.IsPrime := Ideal.IsPrime.comap _
    have hQσ : idealSet Qσ = σ '' idealSet Qa := by
      rw [idealSet_comap]
      ext y
      constructor
      · rintro ⟨hyP, hyσ⟩
        obtain ⟨x, hx, rfl⟩ := hyσ
        exact ⟨x, (hQa_mem x).2 ⟨hx, hyP⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hxD, hσx⟩ := (hQa_mem x).1 hx
        exact ⟨hσx, CentreLocus.apply_mem_autImage K hxD⟩
    have hlσ := liesOver_autImage K σ hQap hQσp hQσ hla
    have hlC' : LiesOverPoint K C PC R' := liesOver_of_le_of_trace K hσC.1 hPCp (idealSet_comap hσC.1 PC).symm hlσ
    obtain ⟨W, ⟨J, hJ, -, rfl, -⟩, hYW⟩ := hcov.2.2.2.2.1
    haveI := hk
    have hWv : IsNormalVariety (normalizedBlowup X J) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hcov.2.1 hJ).1
    have hR₀Y : R₀ ∈ Y := by rw [← hY0]; exact hR₀
    have heqR : R' = R₀ := eq_of_liesOver_of_isVariety K (normalizedBlowup X J) hWv (hYW.1 hR'Y) (hYW.1 hR₀Y) C PC hPCp hlC' hlC
    rw [heqR] at hl0
    exact ⟨hR₀, (sys i).pair a, Q0, hQ0p, hl0, hnotEt⟩
  · intro R hR hoff
    obtain ⟨-, c, Q, hQ, hlR, hnet⟩ := hR
    obtain ⟨R₁, hR₁X, hdom, h1⟩ := hoff
    apply hnet
    exact (hcov.2.2.2.2.2.2.2.2.1 c).2.2.2.2.2.2.2 Q hQ ⟨R₁, hR₁X, liesOver_of_dominates K hlR hdom, h1⟩

theorem stageChainResolutionProperties_holds (Good : CoverGoodness k E) : StageChainResolutionProperties Good :=
  stageChainResolutionProperties_of_chainCentersOverNonEtaleLocus_chainStepIsoWhereUnit Good (chainCentersOverNonEtaleLocus_holds Good) (chainStepIsoWhereUnit_holds Good)

end Foliation.AllRanks.Global.Stages
