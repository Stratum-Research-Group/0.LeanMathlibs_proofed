import Foliation.AllRanks.Local.TowerCharts.TowerChartRationalAssembly
import Foliation.AllRanks.Local.TowerCharts.TowerChartKapEnlargement

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists TowerCharts CodimOne.CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E}

theorem actsAsDualCoordinate_apply_coord_eq {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
    {θ θ' : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Derivation k E E}
    (h : ∀ e e', S.ActsAsDualCoordinate c M θ e e') (h' : ∀ e e', S.ActsAsDualCoordinate c M θ' e e')
    (e e' : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim) :
    θ e (chartRingCoordinates S c M e') = θ' e (chartRingCoordinates S c M e') := by
  have H := h e e'
  have H' := h' e e'
  unfold ActsAsDualCoordinate at H H'
  by_cases hee : e = e'
  · subst hee
    have A := H.1 rfl
    have A' := H'.1 rfl
    rcases e with (i | j | p) | i
    · exact (A.1 trivial).trans (A'.1 trivial).symm
    · exact (A.2 id).trans (A'.2 id).symm
    · exact (A.2 id).trans (A'.2 id).symm
    · by_cases hi : (i : ℕ) < S.numRoots
      · exact (A.1 hi).trans (A'.1 hi).symm
      · exact (A.2 hi).trans (A'.2 hi).symm
  · have A := H.2 hee
    have A' := H'.2 hee
    rcases e' with (i | j | p) | i
    · exact A.trans A'.symm
    · exact A.trans A'.symm
    · exact A.trans A'.symm
    · exact A.trans A'.symm

theorem actsAsDualCoordinate_congr {c c' : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} (hgam : c'.exponent = c.exponent) (ha : c'.center = c.center)
    (hrho : c'.radius = c.radius) {θ : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Derivation k E E}
    {e e' : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim} (h : S.ActsAsDualCoordinate c' M θ e e') :
    S.ActsAsDualCoordinate c M θ e e' := by
  have hxp : S.chartMonomialCoord c' = S.chartMonomialCoord c := by funext i; unfold chartMonomialCoord; rw [hgam]
  have hu : c'.normalizedCoord = c.normalizedCoord := by funext p; unfold TowerChart.normalizedCoord; rw [ha, hrho]
  unfold ActsAsDualCoordinate at h ⊢
  rw [hxp, hu] at h
  exact h

theorem memMonomialMulLogDerivations_mono_of_sameLattice (hS : S.IsStandardRings) {c c' : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} (hc : c.IsTowerChart)
    (hc' : c'.IsTowerChart) (hgam : c'.exponent = c.exponent) (ha : c'.center = c.center) (hrho : c'.radius = c.radius)
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hRR : S.chartScaledHenselization c M ≤ S.chartScaledHenselization c' M) (g : E) (X : Derivation k E E)
    (hX : MemMonomialMulLogDerivations (S.chartScaledHenselization c M) (S.chartBoundary c M) g X) : MemMonomialMulLogDerivations (S.chartScaledHenselization c' M) (S.chartBoundary c' M) g X := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hL1, -, -, -, -, -, -, h7, -, -, -, -, -, h10, -⟩ :=
    allStatements_of_std S.residueField S.frame hS.frame_standard
  have h1 : CoefficientFieldLifts S := (hasSettingValuationFacts_of_toIsStandardRings hS).b2L1
  have hReg := regularSystemOfParametersAlgebraicIndependent.{u}
  obtain ⟨θ, -, hθc, hspan⟩ := exists_dual_basis_chartLogDerivations hS h1 hL1 h7 h10 hReg c hc M hM
  obtain ⟨θ', hθ'L, hθ'c, -⟩ := exists_dual_basis_chartLogDerivations hS h1 hL1 h7 h10 hReg c' hc' M hM
  have hθ'c0 : ∀ e e', S.ActsAsDualCoordinate c M θ' e e' := fun e e' => actsAsDualCoordinate_congr hgam ha hrho (hθ'c e e')
  have heq : ∀ e, θ e = θ' e := fun e => by
    have hz := derivation_eq_zero_of_kills_chartRingCoordinates hS h1 hL1 h7 hReg hc hM (θ e - θ' e) (fun e' => by
      rw [Derivation.sub_apply, actsAsDualCoordinate_apply_coord_eq hθc hθ'c0 e e', sub_self])
    exact sub_eq_zero.1 hz
  obtain ⟨V, hV, rfl⟩ := hX
  obtain ⟨gg, hgg, hVeq⟩ := hspan V hV
  refine ⟨V, ⟨fun s hs => ?_, fun x hx => ?_⟩, rfl⟩
  · rw [hVeq, CodimOne.CurvesInputs.derivation_finset_sum_apply]
    refine Subalgebra.sum_mem _ fun e _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, heq e]
    exact Subalgebra.mul_mem _ (hRR (hgg e)) ((hθ'L e).1 s hs)
  · have hh : ∀ e, ∃ h ∈ S.chartScaledHenselization c' M, θ' e x = x * h := fun e => (hθ'L e).2 x hx
    choose h hhR hhx using hh
    refine ⟨∑ e, gg e * h e, Subalgebra.sum_mem _ fun e _ => Subalgebra.mul_mem _ (hRR (hgg e)) (hhR e), ?_⟩
    rw [hVeq, CodimOne.CurvesInputs.derivation_finset_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, heq e, hhx e]
    ring

end Foliation.AllRanks.Local.TowerCharts

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def TowerChartKapEnlargementTransfersLam : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (L : TowerChartList S), L.IsValid → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) → MeetsTowerChartRules S L Cq c M →
      ∃ c' : TowerChart S.frame S.extendedTower, c'.exponent = c.exponent ∧ c'.center = c.center ∧ c'.radius = c.radius ∧ c.residueField ≤ c'.residueField ∧ c'.IsTowerChart ∧
        MeetsTowerChartRules S L Cq c' M ∧ (∀ Q : RequirementRules S.extendedTower, Q.Meets c → Q.Meets c') ∧ S.chartScaledHenselization c M ≤ S.chartScaledHenselization c' M ∧
        (∃ mp : ℕ, ClearsExponentDenominators S c' mp ∧ ∃ ζ ∈ c'.residueField, IsPrimitiveRoot ζ mp) ∧
        ∀ (g : E) (X : Derivation k E E), MemMonomialMulLogDerivations (S.chartScaledHenselization c M) (S.chartBoundary c M) g X → MemMonomialMulLogDerivations (S.chartScaledHenselization c' M) (S.chartBoundary c' M) g X

theorem towerChartKapEnlargementTransfersLam : TowerChartKapEnlargementTransfersLam (k := k) (Ω := Ω) (E := E) := by
  intro S hSG L hL Cq hCq c M hM hm
  obtain ⟨c', hgam, ha, hrho, hkap, hc', hm', hQ, hRR, hmp⟩ := towerChartResidueFieldEnlargementExists S hSG L hL Cq hCq c M hM hm
  exact ⟨c', hgam, ha, hrho, hkap, hc', hm', hQ, hRR, hmp, fun g X hX =>
    memMonomialMulLogDerivations_mono_of_sameLattice hSG.toIsStandardRings hm.1 hc' hgam ha hrho hM hRR g X hX⟩

end Foliation.AllRanks.Local.TowerCharts
