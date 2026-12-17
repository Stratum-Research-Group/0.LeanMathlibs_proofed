import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpMulPowIdeal
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem eventually_pull_closeUp_mulIdeal_powIdeal_eq (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) (hJ' : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup X J) J') : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup X J,
      Desingularization.LogRegularModels.pullback X (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J')) R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J' R := by
  have hX0 := hX.1
  obtain ⟨cov, hcf, -, hcc, hXeq⟩ := hX0
  have hsub : ∀ A ∈ cov, Desingularization.LogRegularModels.spec A ⊆ X := fun A hA R hR => by
    rw [hXeq]; exact Set.mem_iUnion₂.2 ⟨A, hA, hR⟩
  have hS : ∀ A ∈ cov, ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S := fun A hA => by
    obtain ⟨S, hf, hSA, -, hg⟩ := hJ A (hcc A hA) (hsub A hA)
    exact ⟨S, hf, hSA, hg⟩
  choose! S hSf hSg using hS
  have hT : ∀ A ∈ cov, ∀ s' ∈ S A, s' ≠ 0 → ∃ T : Set K, T.Finite ∧ T ⊆ normalizedBlowupChart A (S A) s' ∧
      ∀ R ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A (S A) s'), J' R = Desingularization.LogRegularModels.spanIn R T := by
    intro A hA s' hs' h0'
    have hch := (hN.blc_chart (s := s') (hcc A hA) (hSf A hA)).1
    have hsp : Desingularization.LogRegularModels.spec (normalizedBlowupChart A (S A) s') ⊆ Desingularization.LogRegularModels.normalizedBlowup X J := fun R hR =>
      ((hN.charts hX (hsub A hA) (hSg A hA)).2 ⟨s', hs', h0', hR⟩).1
    obtain ⟨T, hTf, hTs, -, hTg⟩ := hJ' _ hch hsp
    exact ⟨T, hTf, hTs, hTg⟩
  choose! T hTf hTs hTg using hT
  obtain ⟨n, hn⟩ := eventually_forall_of_finite (P := fun A d => ∀ s ∈ S A, s ≠ 0 → ∀ t ∈ T A s, ∀ R ∈ Desingularization.LogRegularModels.spec A,
      s ^ d * t ∈ Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J') R) hcf (fun A hA => by
    obtain ⟨n, hn⟩ := eventually_forall_of_finite (P := fun s d => s ≠ 0 → ∀ t ∈ T A s, ∀ R ∈ Desingularization.LogRegularModels.spec A,
        s ^ d * t ∈ Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J') R) (hSf A hA) (fun s hs => by
      by_cases h0 : s = 0
      · exact ⟨0, fun _ _ h => absurd h0 h⟩
      · obtain ⟨n, hn⟩ := eventually_forall_of_finite (P := fun t d => ∀ R ∈ Desingularization.LogRegularModels.spec A,
            s ^ d * t ∈ Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J') R) (hTf A hA s hs h0)
          (fun t ht => eventually_pow_mul_mem_closeUp_mulIdeal_powIdeal hB hN hI hX (hcc A hA) (hsub A hA) (hSf A hA) (hSg A hA) (T A)
            (hTs A hA) (hTg A hA) hs h0 ht)
        exact ⟨n, fun m hm _ => hn m hm⟩)
    exact ⟨n, fun m hm s hs h0 => hn m hm s hs h0⟩)
  refine ⟨n, fun d hd R' hR' => Set.Subset.antisymm ?_ ?_⟩
  · intro f hf
    rw [mulIdeal_eq_span_mul]
    refine (span_le.2 ?_) hf
    rintro g ⟨R₁, -, hdom, hg⟩
    have := hg.2 R' hR' hdom.1
    rwa [mulIdeal_eq_span_mul] at this
  · obtain ⟨R₀, hR₀, hdom⟩ := (hN.var hX hJ).2.1.1 R' hR'
    rw [hXeq] at hR₀
    obtain ⟨A, hA, hR₀A⟩ := Set.mem_iUnion₂.1 hR₀
    obtain ⟨s', hs', h0', hR's⟩ := (hN.charts hX (hsub A hA) (hSg A hA)).1
      ⟨hR', (le_of_mem_spec hB hR₀A).trans hdom.1⟩
    rw [mulIdeal_powIdeal_eq_span_pow_mul_on_chart hB hI hX (hsub A hA) (hSg A hA) hs' h0' (hTg A hA s' hs' h0') hR's d, span_mul_span,
      Set.singleton_mul]
    intro f hf
    refine (span_le.2 ?_) hf
    rintro g ⟨t, ht, rfl⟩
    exact subset_span ⟨R₀, hsub A hA hR₀A, hdom, hn d hd A hA s' hs' h0' t ht R₀ hR₀A⟩

theorem isPrincipalAt_pull_powIdeal_of_liesOver (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X W V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hover : LiesOver V W) (hpr : ∀ R ∈ W, IsPrincipalAt (Desingularization.LogRegularModels.pullback X J) R) (n : ℕ) :
    ∀ R ∈ V, IsPrincipalAt (Desingularization.LogRegularModels.pullback W (powIdeal (Desingularization.LogRegularModels.pullback X J) n)) R := by
  intro R'' hR''
  obtain ⟨R, hRW, hdom⟩ := hover R'' hR''
  have hl := isLocalSubalgebra_of_mem_variety hB hV hVv hR''
  obtain ⟨g, hg⟩ := hpr R hRW
  refine ⟨g ^ n, ?_⟩
  rw [(hI.pull_ops (J := J) hW hl ⟨R, hRW, hdom⟩).2.2 n, powIdeal_eq_span_pow, hI.pull_at hW hRW hl hdom, hg]
  unfold Desingularization.LogRegularModels.spanIn
  rw [span_coe_eq, span_coe_span_of_le hdom.1, span_singleton_pow]

theorem normalizedBlowup_closeUp_mulIdeal_eq_iterated (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (hC : ClosureExtensionProperties k) {X : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J)
    (hJ' : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup X J) J') {d₀ : ℕ} (h1 : ∀ d ≥ d₀, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup X J,
      Desingularization.LogRegularModels.pullback X (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J')) R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J' R)
    {d : ℕ} (hd : d ≥ d₀ + 1) :
    Desingularization.LogRegularModels.normalizedBlowup X (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J')) = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup X J) J' := by
  obtain ⟨hW, hmod, hpr, -⟩ := hN.var hX hJ
  have hJW : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup X J) (Desingularization.LogRegularModels.pullback X J) := (hI.pull_idl hX (isOpenIn_self hV hW) hmod.1 hJ).1
  have hP : ∀ n, Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup X J) (powIdeal (Desingularization.LogRegularModels.pullback X J) n) := fun n => (hI.ops hJW hJ').2.2.1 n
  have hIn : ∀ n, Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) n) J') := fun n => (hI.ops (hP n) hJ').1
  have hCn : ∀ n, Desingularization.LogRegularModels.IsCoherentIdeal X (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) n) J')) :=
    fun n => (hC hX hW (hIn n)).1
  have hloc : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup X J, IsLocalSubalgebra R' := fun R' hR' => isLocalSubalgebra_of_mem_variety hB hV hW hR'
  have hd1 : d - 1 ≥ d₀ := by omega
  have hd' : d - 1 + 1 = d := by omega
  have ha : Desingularization.LogRegularModels.normalizedBlowup X (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J')) =
      Desingularization.LogRegularModels.normalizedBlowup X (mulIdeal J (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) (d - 1)) J'))) := by
    refine hN2.icl hX (hCn d) (hI.ops hJ (hCn (d - 1))).1 fun R hR => ?_
    ext f
    rw [hN2.icl_test hX hmod hloc hR, hN2.icl_test hX hmod hloc hR]
    refine forall₂_congr fun R' hR' => imp_congr_right fun hdom => ?_
    have hl := hloc R' hR'
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal R' (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J') R) =
        Desingularization.LogRegularModels.integralClosureIdeal R' (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J' R') := by
      rw [← (hIcl.span (R := R')).2.1, ← hI.pull_at hX hR hl hdom, h1 d (by omega) R' hR']
    have e2 : Desingularization.LogRegularModels.integralClosureIdeal R' (mulIdeal J (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) (d - 1)) J')) R) =
        Desingularization.LogRegularModels.integralClosureIdeal R' (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J' R') := by
      rw [← (hIcl.span (R := R')).2.1, ← hI.pull_at hX hR hl hdom, (hI.pull_ops hX hl ⟨R, hR, hdom⟩).1,
        mulIdeal_congr_right _ (h1 (d - 1) hd1 R' hR'), mulIdeal_mulIdeal_powIdeal_eq_powIdeal_succ, hd']
    rw [e1, e2]
  rw [ha, (hN2.mul hX hJ (hCn (d - 1))).1, hN.congr (fun R hR => h1 (d - 1) hd1 R hR),
    (hN2.mul hW (hP (d - 1)) hJ').2, (hN2.mul hW hJ' (hP (d - 1))).1]
  obtain ⟨hVv, hVm, -, -⟩ := hN.var hW hJ'
  exact normalizedBlowup_eq_self_of_isPrincipalAt hV hN hVv (hI.pull_idl hW (isOpenIn_self hV hVv) hVm.1 (hP (d - 1))).1
    (isPrincipalAt_pull_powIdeal_of_liesOver hB hV hI hW hVv hVm.1 hpr (d - 1))

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp

namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupComp (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (hC : ClosureExtensionProperties k) : NormalizedBlowupComp k := by
  intro K _ _ X J J' hX hJ hJ'
  obtain ⟨d₀, h1⟩ := NormalizedBlowupComp.eventually_pull_closeUp_mulIdeal_powIdeal_eq hB hN hI hX hJ hJ'
  exact ⟨d₀ + 1, fun d hd => ⟨h1 d (by omega),
    NormalizedBlowupComp.normalizedBlowup_closeUp_mulIdeal_eq_iterated hB hV hI hIcl hN hN2 hC hX hJ hJ' h1 hd⟩⟩

end Desingularization.SemistableReduction.BirationalAlgebra
