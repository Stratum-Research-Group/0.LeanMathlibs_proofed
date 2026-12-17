import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupComp
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupOfPrincipal
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupChartAway
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ExtendFromIdealMul
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedNormalizedBlowup
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem eventually_pullback_extendFrom_idealMul_eq (hB : SpecLocalizationProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hI : IdealSheafProperties vk) {X : ModelSpace vk K} {J J' : IdealSheaf vk K} (hX : IsSeparatedVariety X)
    (hJ : IsCoherentIdealSheaf X J) (hJ' : IsCoherentIdealSheaf (normalizedBlowup X J) J') : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ R ∈ normalizedBlowup X J,
      pullback X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) R = idealMul (idealPow (pullback X J) d) J' R := by
  obtain ⟨cov, hcf, -, hcc, hXeq⟩ := hX.1
  have hsub : ∀ A ∈ cov, spec A ⊆ X := fun A hA R hR => by
    rw [hXeq]; exact Set.mem_iUnion₂.2 ⟨A, hA, hR⟩
  have hS : ∀ A ∈ cov, ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S := fun A hA => by
    obtain ⟨S, hf, hSA, -, hg⟩ := hJ A (hcc A hA) (hsub A hA)
    exact ⟨S, hf, hSA, hg⟩
  choose! S hSf hSg using hS
  have hT : ∀ A ∈ cov, ∀ s' ∈ S A, s' ≠ 0 → ∃ T : Set K, T.Finite ∧ T ⊆ normalizedBlowupChart A (S A) s' ∧
      ∀ R ∈ spec (normalizedBlowupChart A (S A) s'), J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
    intro A hA s' hs' h0'
    have hch := (hN.blc_chart (s := s') (hcc A hA) (hSf A hA)).1
    have hsp : spec (normalizedBlowupChart A (S A) s') ⊆ normalizedBlowup X J := fun R hR =>
      ((hN.charts hX (hsub A hA) (hSg A hA)).2 ⟨s', hs', h0', hR⟩).1
    obtain ⟨T, hTf, hTs, -, hTg⟩ := hJ' _ hch hsp
    exact ⟨T, hTf, hTs, hTg⟩
  choose! T hTf hTs hTg using hT
  obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun A d => ∀ s ∈ S A, s ≠ 0 → ∀ t ∈ T A s, ∀ R ∈ spec A,
      s ^ d * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J') R) hcf (fun A hA => by
    obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun s d => s ≠ 0 → ∀ t ∈ T A s, ∀ R ∈ spec A,
        s ^ d * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J') R) (hSf A hA) (fun s hs => by
      by_cases h0 : s = 0
      · exact ⟨0, fun _ _ h => absurd h0 h⟩
      · obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun t d => ∀ R ∈ spec A,
            s ^ d * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J') R) (hTf A hA s hs h0)
          (fun t ht => exists_pow_mul_mem_extendFrom_idealMul hB hN hI hX (hcc A hA) (hsub A hA) (hSf A hA) (hSg A hA) (T A)
            (hTs A hA) (hTg A hA) hs h0 ht)
        exact ⟨n, fun m hm _ => hn m hm⟩)
    exact ⟨n, fun m hm s hs h0 => hn m hm s hs h0⟩)
  refine ⟨n, fun d hd R' hR' => Set.Subset.antisymm ?_ ?_⟩
  · intro f hf
    rw [idealMul_eq_span_mul]
    refine (span_le.2 ?_) hf
    rintro g ⟨R₁, -, hdom, hg⟩
    have := hg.2 R' hR' hdom.1
    rwa [idealMul_eq_span_mul] at this
  · obtain ⟨R₀, hR₀, hdom⟩ := (hN.var hX hJ).2.1.1 R' hR'
    rw [hXeq] at hR₀
    obtain ⟨A, hA, hR₀A⟩ := Set.mem_iUnion₂.1 hR₀
    obtain ⟨s', hs', h0', hR's⟩ := (hN.charts hX (hsub A hA) (hSg A hA)).1
      ⟨hR', (le_of_mem_spec hB hR₀A).trans hdom.1⟩
    rw [idealMul_idealPow_pullback_eq_span_pow_mul hB hI hX (hsub A hA) (hSg A hA) hs' h0' (hTg A hA s' hs' h0') hR's d, span_mul_span,
      Set.singleton_mul]
    intro f hf
    refine (span_le.2 ?_) hf
    rintro g ⟨t, ht, rfl⟩
    exact subset_span ⟨R₀, hsub A hA hR₀A, hdom, hn d hd A hA s' hs' h0' t ht R₀ hR₀A⟩

theorem normalizedBlowup_extendFrom_eq_normalizedBlowup_normalizedBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIcl : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K)
    (hC : ExtendByClosureProperties vk) {X : ModelSpace vk K} {J J' : IdealSheaf vk K} (hX : IsSeparatedVariety X) (hJ : IsCoherentIdealSheaf X J)
    (hJ' : IsCoherentIdealSheaf (normalizedBlowup X J) J') {d₀ : ℕ} (h1 : ∀ d ≥ d₀, ∀ R ∈ normalizedBlowup X J,
      pullback X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) R = idealMul (idealPow (pullback X J) d) J' R)
    {d : ℕ} (hd : d ≥ d₀ + 1) :
    normalizedBlowup X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) = normalizedBlowup (normalizedBlowup X J) J' := by
  obtain ⟨hW, hmod, hpr, -⟩ := hN.var hX hJ
  have hJW : IsCoherentIdealSheaf (normalizedBlowup X J) (pullback X J) := (hI.pull_idl hX (isOpenSubspace_self hV hW) hmod.1 hJ).1
  have hP : ∀ n, IsCoherentIdealSheaf (normalizedBlowup X J) (idealPow (pullback X J) n) := fun n => (hI.ops hJW hJ').2.2.1 n
  have hIn : ∀ n, IsCoherentIdealSheaf (normalizedBlowup X J) (idealMul (idealPow (pullback X J) n) J') := fun n => (hI.ops (hP n) hJ').1
  have hCn : ∀ n, IsCoherentIdealSheaf X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) n) J')) :=
    fun n => (hC hX hW (hIn n)).1
  have hloc : ∀ R' ∈ normalizedBlowup X J, IsLocalSubalgebra R' := fun R' hR' => isLocalSubalgebra_of_mem_of_isSeparatedVariety hB hV hW hR'
  have hd1 : d - 1 ≥ d₀ := by omega
  have hd' : d - 1 + 1 = d := by omega
  have ha : normalizedBlowup X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) =
      normalizedBlowup X (idealMul J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) (d - 1)) J'))) := by
    refine hN2.icl hX (hCn d) (hI.ops hJ (hCn (d - 1))).1 fun R hR => ?_
    ext f
    rw [hN2.icl_test hX hmod hloc hR, hN2.icl_test hX hmod hloc hR]
    refine forall₂_congr fun R' hR' => imp_congr_right fun hdom => ?_
    have hl := hloc R' hR'
    have e1 : GlobalPrincipalization.integralClosureIdeal R' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J') R) =
        GlobalPrincipalization.integralClosureIdeal R' (idealMul (idealPow (pullback X J) d) J' R') := by
      rw [← (hIcl.span (R := R')).2.1, ← hI.pull_at hX hR hl hdom, h1 d (by omega) R' hR']
    have e2 : GlobalPrincipalization.integralClosureIdeal R' (idealMul J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) (d - 1)) J')) R) =
        GlobalPrincipalization.integralClosureIdeal R' (idealMul (idealPow (pullback X J) d) J' R') := by
      rw [← (hIcl.span (R := R')).2.1, ← hI.pull_at hX hR hl hdom, (hI.pull_ops hX hl ⟨R, hR, hdom⟩).1,
        idealMul_congr_right _ (h1 (d - 1) hd1 R' hR'), idealMul_idealMul_idealPow, hd']
    rw [e1, e2]
  rw [ha, (hN2.mul hX hJ (hCn (d - 1))).1, hN.congr (fun R hR => h1 (d - 1) hd1 R hR),
    (hN2.mul hW (hP (d - 1)) hJ').2, (hN2.mul hW hJ' (hP (d - 1))).1]
  obtain ⟨hVv, hVm, -, -⟩ := hN.var hW hJ'
  exact normalizedBlowup_eq_self_of_isPrincipalAt hV hN hVv (hI.pull_idl hW (isOpenSubspace_self hV hVv) hVm.1 (hP (d - 1))).1
    (isPrincipalAt_pullback_idealPow_of_isOver hB hV hI hW hVv hVm.1 hpr (d - 1))

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedNormalizedBlowup
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem iteratedBlowupEqBlowup_of_normalizedBlowupIdentities {K : Type u} [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIcl : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K)
    (hC : ExtendByClosureProperties vk) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedBlowupEqBlowup vk K := by
  intro X J J' hX hJ hJ'
  obtain ⟨d₀, h1⟩ := IteratedNormalizedBlowup.eventually_pullback_extendFrom_idealMul_eq hB hN hI hX hJ hJ'
  exact ⟨d₀ + 1, fun d hd => ⟨h1 d (by omega),
    IteratedNormalizedBlowup.normalizedBlowup_extendFrom_eq_normalizedBlowup_normalizedBlowup hB hV hI hIcl hN hN2 hC hX hJ hJ' h1 hd⟩⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
