import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdealPullback
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TubeCenter
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem idealNorm_pos_of_isCosupportedIn_boundary (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) (hPt : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K)
    {W V : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} (hW : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W) (hJ : IsCoherentIdealSheaf V J)
    (hc : IsCosupportedIn V J (pullback F.X F.π)) (hw : w ∈ F.tube V) : 0 < idealNorm V J w := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨v1, -, -, -, -, iff⟩ := normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ0
  obtain ⟨h1, h2, R, hR, c⟩ := hw
  have wW : w.R ∈ normalizedBlowup F.X J0 := ((iff w.R).2 ⟨h1, h2⟩).1
  have RW := hVW.1 hR
  have ws : w.R ∈ spec R := (hV.gen v1 RW).2 ⟨wW, c.1⟩
  obtain ⟨A, -, hA, sA⟩ := hVW.2 R hR
  have wV : w.R ∈ V := sA (hB.trans hA ws)
  have Vv : IsSeparatedVariety V := hV.openVar K V _ v1 hVW ⟨R, hR⟩
  have o : (1 : K) ∈ J w.R := one_mem_of_one_mem_radical (span_apply_eq (isOpenSubspace_self_of_isSeparatedVariety Vv) hJ wV) (hc _ wV (one_mem_pullback_of_one_mem_boundaryIdeal h1 h2))
  rw [hI.gen Vv hJ hR wV c.1] at o
  have ex : ∃ f ∈ J R, 0 < w.v f := by
    by_contra hn
    push Not at hn
    have := (toFun_le_of_mem_span (trivialSeminorm_hasCenter_support w) (fun x hx => c.1 (apply_subset (isOpenSubspace_self_of_isSeparatedVariety Vv) hJ hR hx)) le_rfl (fun f hf => by
      have : w.v f = 0 := le_antisymm (hn f hf) (w.nonneg f)
      simp [trivialSeminorm, this]) 1 o).2
    rw [(trivialSeminorm w).one] at this
    norm_num at this
  obtain ⟨f, hf, fp⟩ := ex
  obtain ⟨T, tf, tsub, ⟨t, ht, -⟩, e⟩ := exists_finite_span_eq (isOpenSubspace_self_of_isSeparatedVariety Vv) hJ hR
  exact lt_of_lt_of_le fp ((hPt.norm Vv hR c tf ⟨t, ht⟩ tsub e).2 f hf)

theorem isAdmissibleIdeal_mul_add_pow_integralClosure (hI : IdealSheafProperties vk) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hII : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureGradingInvariant vk K) {V : ModelSpace vk K} {I J : IdealSheaf vk K}
    (hVo : IsOpenSubspace V V) (hIq : F.IsAdmissibleIdeal V I) (hJq : F.IsAdmissibleIdeal V J) :
    F.IsAdmissibleIdeal V (idealMul I J) ∧ F.IsAdmissibleIdeal V (idealAdd I J) ∧ (∀ n, F.IsAdmissibleIdeal V (idealPow I n)) ∧ F.IsAdmissibleIdeal V (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I) := by
  obtain ⟨o1, o2, o3, -, -⟩ := hI.ops hIq.1 hJq.1
  obtain ⟨i1, i2, i3, -, -⟩ := hI.ops_inv hIq.1 hIq.2.1 hJq.2.1
  obtain ⟨c1, c2, -, c3, -, -⟩ := hI.ops_cos hVo hIq.1 hJq.1 hIq.2.2
  refine ⟨⟨o1, i1, c1 hJq.2.2⟩, ⟨o2, i2, c2⟩, fun n => ⟨o3 n, i3 n, c3 n⟩,
    ⟨hIc.idl hIq.1, hII hIq.1 hIq.2.1, ?_⟩⟩
  intro R hR f hf
  obtain ⟨fR, n, hn⟩ := hIq.2.2 R hR hf
  exact ⟨fR, n, span_mono (subset_integralClosureIdeal R (I R)) hn⟩

theorem powUniformizerLeIdeal_of_idealSheafProperties (hI : IdealSheafProperties vk) : Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace.PowUniformizerLeIdeal vk K := by
  intro j F J hJ
  exact hI.pow_le F.var hJ.1 F.idl (isCosupportedIn_boundaryIdeal hI hJ)

theorem pullbackIdealQuasiCoherent_of_normalizedBlowupIdentities (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) : Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace.PullbackIdealQuasiCoherent vk K := by
  intro j F W V J hW hVW hJ
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨v1, v2, md, -⟩ := normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ0
  have pq := hI.pull_idl (W := F.X) (W' := normalizedBlowup F.X J0) (J := J) F.var (isOpenSubspace_self_of_isSeparatedVariety v1) md.1 hJ.1
  exact isAdmissibleIdeal_of_subset ⟨pq.1, pq.2.2 F.G F.inv v2 hJ.2.1, pq.2.1 F.π (isCosupportedIn_boundaryIdeal hI hJ)⟩ hVW.1

theorem idealExtendsByClosure_of_extendByClosureProperties (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) (hCG : ExtendByClosureProperties vk) :
    Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup.IdealExtendsByClosure vk K := by
  intro j F W V J hW hVW hne hinv hJ
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨v1, v2, -, pq, -⟩ := normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ0
  have Vv := hV.openVar K V _ v1 hVW hne
  obtain ⟨a, b, c, d⟩ := hCG v1 Vv hJ.1
  refine ⟨⟨a, d F.G v2 hinv hJ.2.1, c _ pq.1 fun R hR => ?_⟩, b⟩
  rw [hI.pull_self v1 pq.1 (hVW.1 hR)]
  exact hJ.2.2 R hR

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup
