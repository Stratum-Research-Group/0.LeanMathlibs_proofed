import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UltrafilterLimits
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

theorem isProper {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hR : BoundaryGrowthBound k) (hC : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.cone.{u}) (hB : Desingularization.SemistableReduction.RegularModels.HullDynamics.largeExtension k) : IsProper k := by
  intro P _ _ _ j β i lam φ hBig hlam hbdd hjac hinj hflow hno ρ hρ
  by_contra hcon
  push Not at hcon
  choose b a hb1 ha hev hbr using fun n : ℕ =>
    hcon (1 - 1 / ((n : ℝ) + 1)) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  apply hno
  have : CompleteSpace P := TruncationLimit.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨E, R, Ψ, hmem, hlim, hconst⟩ := TruncationLimit.exists_ultrafilter_limit hBig hC hB (Filter.hyperfilter ℕ)
  have : CompleteSpace E.Q := TruncationLimit.completeSpace_of_sphericallyComplete E.big.sph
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
    exact tendsto_nhds_unique (hlim _) ((TruncationLimit.tendsto_atTop_of_dist b hb1 hbr c hc).mono_left hU)
  · intro m
    exact lt_of_le_of_lt (le_of_tendsto (hlim _) (Eventually.of_forall fun n => ha' n m)) hρ'1
  · intro m
    have xS : (fun n => evalAt (a n) (β m)) ∈ R := hmem _ ⟨supNorm (β m), fun n =>
      SeriesComposition.norm_eval_le (fun m' => (ha' n m').trans hρ'1.le) _ (hbdd m)⟩
    rw [TruncationLimit.tendsto_eval Ψ _ (E.i : P →+* E.Q) hlim hconst hC' (hbdd m) a hρ'0 hρ'1 ha' aS xS]
    have hx : (⟨_, xS⟩ : R) = ⟨_, hC' (constantCoeff (β m))⟩ +
        if m = i then ⟨_, hC' lam⟩ * ⟨_, bS⟩ else 0 := by
      apply Subtype.ext; funext n
      show evalAt (a n) (β m) = _
      rw [hev n m]
      split_ifs <;> rfl
    rw [hx]
    split_ifs
    · rw [map_add, map_mul, hconst, hconst]
    · rw [map_add, map_zero, hconst]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
