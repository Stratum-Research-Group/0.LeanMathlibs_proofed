import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.UltrafilterLimit
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

theorem lineParamBoundedOfNotOverconvergent_of_rescaledUltralimitExists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hR : OverconvergentOfGaussPointFiber k) (hC : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.RescaledUltralimitExists.{u}) (hB : Desingularization.LogResolution.FiberSystems.ExistsBigIsometricExtension k) : LineParamBoundedOfNotOverconvergent k := by
  intro P _ _ _ j β i lam φ hBig hlam hbdd hjac hinj hflow hno ρ hρ
  by_contra hcon
  push Not at hcon
  choose b a hb1 ha hev hbr using fun n : ℕ =>
    hcon (1 - 1 / ((n : ℝ) + 1)) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  apply hno
  have : CompleteSpace P := UltrafilterEvaluation.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨E, R, Ψ, hmem, hlim, hconst⟩ := UltrafilterEvaluation.exists_ringHom_tendsto_norm_ultrafilter hBig hC hB (Filter.hyperfilter ℕ)
  have : CompleteSpace E.Q := UltrafilterEvaluation.completeSpace_of_sphericallyComplete E.big.sph
  have hρ'0 : 0 ≤ max ρ 0 := le_max_right _ _
  have hρ'1 : max ρ 0 < 1 := max_lt hρ one_pos
  have ha' : ∀ n m, ‖a n m‖ ≤ max ρ 0 := fun n m => (ha n m).trans (le_max_left _ _)
  have hC' : ∀ c : P, (fun _ : ℕ => c) ∈ R := fun c => hmem _ ⟨‖c‖, fun _ => le_rfl⟩
  have bS : (fun n => b n) ∈ R := hmem _ ⟨1, fun n => (hb1 n).le⟩
  have aS : ∀ m, (fun n => a n m) ∈ R := fun m => hmem _ ⟨1, fun n => (ha' n m).trans hρ'1.le⟩
  have hU : (↑(Filter.hyperfilter ℕ) : Filter ℕ) ≤ atTop :=
    Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  refine hR P j β i lam φ hBig hlam hbdd hjac hinj hflow E (Ψ ⟨_, bS⟩) (fun m => Ψ ⟨_, aS m⟩)
    ?_ ?_ ?_
  · intro c hc
    rw [← hconst c (hC' c), ← map_sub]
    exact tendsto_nhds_unique (hlim _) ((UltrafilterEvaluation.tendsto_norm_sub_nhds_one b hb1 hbr c hc).mono_left hU)
  · intro m
    exact lt_of_le_of_lt (le_of_tendsto (hlim _) (Eventually.of_forall fun n => ha' n m)) hρ'1
  · intro m
    have xS : (fun n => Desingularization.NonarchimedeanAnalysis.evalTsum (a n) (β m)) ∈ R := hmem _ ⟨Desingularization.NonarchimedeanAnalysis.supNorm (β m), fun n =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m' => (ha' n m').trans hρ'1.le) _ (hbdd m)⟩
    rw [UltrafilterEvaluation.evalTsum_map_eq_apply_of_tendsto Ψ _ (E.i : P →+* E.Q) hlim hconst hC' (hbdd m) a hρ'0 hρ'1 ha' aS xS]
    have hx : (⟨_, xS⟩ : R) = ⟨_, hC' (constantCoeff (β m))⟩ +
        if m = i then ⟨_, hC' lam⟩ * ⟨_, bS⟩ else 0 := by
      apply Subtype.ext
      funext n
      show Desingularization.NonarchimedeanAnalysis.evalTsum (a n) (β m) = _
      rw [hev n m]
      split_ifs <;> rfl
    rw [hx]
    split_ifs
    · rw [map_add, map_mul, hconst, hconst]
    · rw [map_add, map_zero, hconst]

end Desingularization.LogResolution.ArtinSchreierFlows
