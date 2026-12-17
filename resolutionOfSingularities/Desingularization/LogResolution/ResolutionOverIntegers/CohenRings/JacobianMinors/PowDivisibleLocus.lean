import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.ProjectiveReembedding.PowDivisibleLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CenteredDivisibleLocus
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.OpennessOfSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.IdealPowerLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.NormalizedBlowupPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

namespace NormalizationMonotone
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem normalization_mono (hB : ChartAxioms k) {B B' : Subalgebra k K} (h : B ≤ B') :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B' := by
  apply Algebra.adjoin_mono
  intro x hx
  exact hB.normal_val.mpr fun O hO hB' => hB.normal_val.mp hx O hO (h.trans hB')
end NormalizationMonotone

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem hasStructureNearOfNormalizedBlowupSnc_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.HasStructureNearOfNormalizedBlowupSnc Λ p κ red s t φ := by
  intro hB KY _ _ _ FN hs w hw
  have hMo := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hM : FN.IsBlowupModel (normalizedBlowup FN.X FN.π) := ⟨FN.π, (hMo.self FN).2, rfl⟩
  obtain ⟨hvar, hinv, -, -, htube, -⟩ := hMo.var hM
  obtain ⟨R, ⟨hRW, -⟩, -⟩ := hMo.centre hM hw.1
  refine ⟨{ W := normalizedBlowup FN.X FN.π, V := normalizedBlowup FN.X FN.π, model := hM,
            op := ⟨le_rfl, fun R hR => LiftedSeminorms.exists_isNormalAffineChart_of_mem hvar hR⟩, ne := ⟨R, hRW⟩, inv := hinv,
            snc := hs }, ?_⟩
  refine ⟨Set.singleton_subset_iff.2 hw, Set.univ, @isOpen_univ _ FN.topology, Set.subset_univ _, ?_⟩
  rintro x ⟨-, hx⟩
  show x ∈ FN.tube (normalizedBlowup FN.X FN.π)
  rw [htube]; exact hx.1

theorem existsOpenNormPowLtIdealNorm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.ExistsOpenNormPowLtIdealNorm Λ p κ red s t φ := by
  intro hB KY _ _ _ FY FN hX hsub w hw hn
  letI : TopologicalSpace (LocalSeminorm Λ KY) := FY.topology
  have hvar := FY.var
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hWW : IsOpenSubspace FY.X FY.X := ⟨le_rfl, fun R hR => LiftedSeminorms.exists_isNormalAffineChart_of_mem hvar hR⟩
  have hnI : IsCoherentIdeal FY.X FN.π := hX ▸ FN.idl
  obtain ⟨M, hM⟩ := exists_nat_gt (idealNorm FY.X FN.π w)⁻¹
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (inv_pos.mpr hn) hM
    exact_mod_cast this
  have hexp : Real.exp (-(M : ℝ)) < idealNorm FY.X FN.π w := by
    rw [Real.exp_neg]
    apply inv_lt_of_inv_lt₀ hn
    exact lt_of_lt_of_le hM (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  have hππ : IsCosupportedIn FY.X FY.π FY.π := fun R hR f hf =>
    ⟨(hI.at_pt hWW FY.idl hR).1 hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hpowi : IsCoherentIdeal FY.X (idealPow FY.π M) := (hI.ops FY.idl FY.idl).2.2.1 M
  have hpowc : IsCosupportedIn FY.X (idealPow FY.π M) FY.π := (hI.ops_cos hWW FY.idl FY.idl hππ).2.2.2.1 M
  have hJi : IsCoherentIdeal FY.X (idealAdd (idealPow FY.π M) FN.π) := (hI.ops hpowi hnI).2.1
  have hJc : IsCosupportedIn FY.X (idealAdd (idealPow FY.π M) FN.π) FY.π := (hI.ops_cos hWW hpowi hnI hpowc).2.1
  have hcont : Continuous (idealNorm FY.X (idealAdd (idealPow FY.π M) FN.π)) :=
    continuous_iInf_dom (i := ⟨idealAdd (idealPow FY.π M) FN.π, hJi, hJc⟩) continuous_induced_dom
  have hval : ∀ w' ∈ FY.tube FY.X, idealNorm FY.X (idealAdd (idealPow FY.π M) FN.π) w' =
      max (idealNorm FY.X FY.π w' ^ M) (idealNorm FY.X FN.π w') ∧
        idealNorm FY.X (idealPow FY.π M) w' = idealNorm FY.X FY.π w' ^ M := by
    rintro w' ⟨-, -, R, hR, hc⟩
    have hops := hP.norm_ops hvar hpowi hnI ⟨R, hR, hc⟩
    have hpow := (hP.norm_ops hvar FY.idl FY.idl ⟨R, hR, hc⟩).2.2.1 M
    rw [hops.2.1, hpow]
    exact ⟨rfl, rfl⟩
  have hL : ∀ w' ∈ FY.normSphere, idealNorm FY.X FY.π w' ^ M = Real.exp (-(M : ℝ)) := by
    intro w' hw'
    rw [hw'.2, ← Real.exp_nat_mul]; congr 1; ring
  refine ⟨M, hMpos, idealNorm FY.X (idealAdd (idealPow FY.π M) FN.π) ⁻¹' Set.Ioi (Real.exp (-(M : ℝ))),
    hcont.isOpen_preimage _ isOpen_Ioi, ?_, ?_⟩
  · change Real.exp (-(M : ℝ)) < idealNorm FY.X (idealAdd (idealPow FY.π M) FN.π) w
    rw [(hval w hw.1).1]
    exact lt_of_lt_of_le hexp (le_max_right _ _)
  · rintro w' ⟨hU, hw'L⟩
    have hU' : Real.exp (-(M : ℝ)) < idealNorm FY.X (idealAdd (idealPow FY.π M) FN.π) w' := hU
    rw [(hval w' hw'L.1).1, hL w' hw'L] at hU'
    rw [(hval w' hw'L.1).2, hL w' hw'L]
    rcases lt_max_iff.mp hU' with h | h
    · exact absurd h (lt_irrefl _)
    · exact h

theorem powDivisibleLocusIsOpenAndSnc_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.PowDivisibleLocusIsOpenAndSnc Λ p κ red s t φ := by
  intro hB KY _ _ _ FY FN hX hle M J₂ _hM hQ hS
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN
  have hJ₂ : IsCoherentIdeal FY.X J₂ := hX ▸ hQ.1
  obtain ⟨hWv, hWm, -, -⟩ := hN.var FY.var hJ₂
  have hWo : IsOpenSubspace (normalizedBlowup FY.X J₂) (normalizedBlowup FY.X J₂) := ModelProperties.isOpenSubspace_self hWv
  have hnnX : IsCoherentIdeal FY.X FN.π := hX ▸ FN.idl
  have hπM : IsCoherentIdeal FY.X (idealPow FY.π M) := (hI.ops FY.idl FY.idl).2.2.1 M
  have hpn : IsCoherentIdeal (normalizedBlowup FY.X J₂) (pullback FY.X FN.π) := (hI.pull_idl FY.var hWo hWm.1 hnnX).1
  have hpπ : IsCoherentIdeal (normalizedBlowup FY.X J₂) (pullback FY.X FY.π) := (hI.pull_idl FY.var hWo hWm.1 FY.idl).1
  have hpM : IsCoherentIdeal (normalizedBlowup FY.X J₂) (pullback FY.X (idealPow FY.π M)) := (hI.pull_idl FY.var hWo hWm.1 hπM).1
  refine ⟨(hI.le_open hWo hpM hpn).1, ?_⟩
  rintro R ⟨hRW, hRle⟩
  obtain ⟨hsnc, hpr⟩ := hS R hRW
  refine ⟨?_, hpr⟩
  have hloc : IsLocalSubalgebra R := by
    obtain ⟨A, -, hRA, -⟩ := hWo.2 R hRW
    exact (NormalAffineChart.mem_spec_iff.1 hRA).1
  have hπR : pullback FY.X FY.π R ⊆ R := (hI.at_pt hWo hpπ hRW).1
  have hsub : pullback FY.X FN.π R ⊆ pullback FY.X FY.π R :=
    Submodule.span_mono (fun f ⟨R₀, hR₀, hd, hf⟩ => ⟨R₀, hR₀, hd, hle R₀ hR₀ hf⟩)
  have hpow : pullback FY.X (idealPow FY.π M) R = idealPow (pullback FY.X FY.π) M R :=
    (hI.pull_ops (I := FY.π) (J := FY.π) FY.var hloc (hWm.1 R hRW)).2.2 M
  refine Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.RadicalSnc.isSncAt_of_radicalIn_eq hsnc.1 (hI.at_pt hWo hpn hRW).1 ?_
  apply Set.Subset.antisymm
  · exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.RadicalSnc.radicalIn_subset_radicalIn (fun f hf => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.RadicalSnc.subset_radicalIn hπR (hsub hf))
  · apply Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.RadicalSnc.radicalIn_subset_radicalIn
    intro f hf
    refine ⟨hπR hf, M, ?_⟩
    have h1 : f ^ M ∈ pullback FY.X (idealPow FY.π M) R := by
      rw [hpow]
      exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) M
    exact Submodule.subset_span (hRle h1)

theorem isAdmissibleAddPowAndContainsPowDivisibleLocus : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.IsAdmissibleAddPowAndContainsPowDivisibleLocus Λ p κ red s t φ := by
  intro hB KY _ _ _ FY FN hX _hle M a J₂ _hM _ha hJ₂ hpa
  have hvar := FY.var
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hBa := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  have hJ₂i : IsCoherentIdeal FY.X J₂ := hX ▸ hJ₂.1
  have hWW : IsOpenSubspace FY.X FY.X := ⟨le_rfl, fun R hR => LiftedSeminorms.exists_isNormalAffineChart_of_mem hvar hR⟩
  have hππ : IsCosupportedIn FY.X FY.π FY.π := fun R hR f hf =>
    ⟨(hI.at_pt hWW FY.idl hR).1 hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hpowi : IsCoherentIdeal FY.X (idealPow FY.π (M * a)) := (hI.ops FY.idl FY.idl).2.2.1 (M * a)
  have hpowc : IsCosupportedIn FY.X (idealPow FY.π (M * a)) FY.π := (hI.ops_cos hWW FY.idl FY.idl hππ).2.2.2.1 (M * a)
  have hcos := (hI.ops_cos hWW hpowi hJ₂i hpowc).2.2.1
  refine ⟨⟨(hI.ops hJ₂i hpowi).2.1, isHomogeneousIdeal_zero _ (hI.ops hJ₂i hpowi).2.1, fun R hR => ?_⟩, ?_⟩
  · rw [hI.pull_self hvar FY.idl hR]; exact hcos R hR
  rintro R ⟨hRW, hsub⟩
  have hnorm : ∀ x : KY, IsIntegral R x → x ∈ R := (normalizedBlowupIntegrallyClosed (k := Λ)) KY FY.X J₂ R hRW
  obtain ⟨R0, hR0, j, hj, hj0, A, rfl, hRA, hdom⟩ := hRW
  have hAR := (hBa.spec_iff.mp hRA).2.1
  have hloc : IsLocalSubalgebra R := (hBa.spec_iff.mp hRA).1
  have hR0R : R0 ≤ R := hdom.1
  have hex : ∃ R1 ∈ FY.X, Dominates R R1 := ⟨R0, hR0, hdom⟩
  have hJdiv : ∀ f ∈ pullback FY.X J₂ R, f / j ∈ R := by
    intro f hf
    rw [hI.pull_at hvar hR0 hloc hdom] at hf
    change f ∈ Submodule.span R _ at hf
    induction hf using Submodule.span_induction with
    | mem y hy => exact hAR (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BlowupChartPoints.le_normalization hBa _ (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
    | zero => rw [zero_div]; exact R.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact R.add_mem hx hy
    | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact R.mul_mem r.2 hx
  have hchain : pullback FY.X (idealPow FY.π (M * a)) R ⊆ pullback FY.X J₂ R := by
    have e1 := (hI.pull_ops (I := FY.π) (J := FY.π) hvar hloc hex).2.2 (M * a)
    have e2 := (hI.pull_ops (I := FY.π) (J := FY.π) hvar hloc hex).2.2 M
    have e3 := (hI.pull_ops (I := FN.π) (J := FN.π) hvar hloc hex).2.2 a
    have h1 : pullback FY.X (idealPow FY.π (M * a)) R = idealPow (pullback FY.X (idealPow FY.π M)) a R := by
      rw [e1, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IdealPower.idealPow_mul]; exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IdealPower.idealPow_congr e2.symm a
    rw [h1]
    refine (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IdealPower.idealPow_mono hsub a).trans ?_
    rw [show idealPow (pullback FY.X FN.π) a R = pullback FY.X (idealPow FN.π a) R from e3.symm]
    exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IdealPower.pullback_mono hpa R
  have hmem : ∀ f ∈ idealAdd J₂ (idealPow FY.π (M * a)) R0, f / j ∈ R := by
    intro f hf
    change f ∈ Submodule.span R0 _ at hf
    induction hf using Submodule.span_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hAR (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BlowupChartPoints.le_normalization hBa _ (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
      · exact hJdiv y (hchain (Submodule.subset_span ⟨R0, hR0, hdom, hy⟩))
    | zero => rw [zero_div]; exact R.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact R.add_mem hx hy
    | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact R.mul_mem (hR0R r.2) hx
  have hJ₂sub : J₂ R0 ⊆ idealAdd J₂ (idealPow FY.π (M * a)) R0 := fun x hx => Submodule.subset_span (Or.inl hx)
  have hB'R : Algebra.adjoin Λ ((R0 : Set KY) ∪ (fun f => f / j) '' idealAdd J₂ (idealPow FY.π (M * a)) R0) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hR0R hx
    · exact hmem f hf
  refine ⟨R0, hR0, j, hJ₂sub hj, hj0, _, rfl,
    hBa.mid hRA (NormalizationMonotone.normalization_mono hBa (Algebra.adjoin_mono ?_)) (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BlowupChartPoints.normalization_le hBa hnorm hB'R), hdom⟩
  exact Set.union_subset_union_right _ (Set.image_mono hJ₂sub)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
