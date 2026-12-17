import Desingularization.SemistableReduction.LocalDominatingModels.CubeRestriction
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.SlicingBound
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace OneVariableCubeSlices

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.OneVariableCubeSlices.idealNorm_pos_of_isAdmissibleIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : 0 < A.idealNorm J w :=
  (_root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.exists_eq_idealNorm_and_pos_and_le_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties hw).choose_spec hJ).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.OneVariableCubeSlices.isOneVariableCube_of_isCube {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] [Unique ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i (v default) (N default) := by
  have hr : Set.range (fun _ : Unit => v default) = Set.range v := by
    rw [Set.range_const, Set.range_unique]
  have hU : ∀ R : Subalgebra k A.K,
      (⋃ a : Unit, (fun f => i f / v default) '' powIdeal A.F.π (N default) R) =
        ⋃ a : ι, (fun f => i f / v a) '' powIdeal A.F.π (N a) R := by
    intro R
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨-, hx⟩
      exact ⟨default, hx⟩
    · rintro ⟨a, hx⟩
      rw [Unique.eq_default a] at hx
      exact ⟨(), hx⟩
  refine ⟨fun _ => hc.pos default, hc.indep.comp (fun _ : Unit => (default : ι)) (fun _ _ _ => rfl),
    by rw [hr]; exact hc.gen, ?_, hc.π_eq, ?_, ?_⟩
  · rw [hc.X_eq]
    unfold cubeExtensionSpace
    simp only [hr, hU]
  · obtain ⟨σ, hσ⟩ := hc.wt
    refine ⟨σ.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique ι Unit)), fun l e f hf => ?_⟩
    have hl := hσ l (fun _ => e ()) f hf
    simp only [Fintype.prod_unique] at hl ⊢
    convert hl using 2
    funext b
    rcases h : σ b with x | x <;> simp [h]
  · exact List.Forall₂.imp (fun m m' h R' hR' =>
      ⟨fun p' hp' => let ⟨p, hp, hi⟩ := (h R' hR').1 p' hp'; ⟨p, hp, hi.1, fun _ => hi.2 default⟩,
       fun p hp => let ⟨p', hp', hi⟩ := (h R' hR').2 p hp; ⟨p', hp', hi.1, fun _ => hi.2 default⟩⟩)
      (hc.lifts : List.Forall₂ _ A.c.M B.c.M)

end OneVariableCubeSlices

end Desingularization.SemistableReduction.Cubes
