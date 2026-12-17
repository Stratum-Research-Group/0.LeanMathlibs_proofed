import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.SliceIdealAtWallPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CenterInBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace OneVariableSlice

theorem idealNorm_pos_of_isAdmissibleIdeal (L : AlgebraicLemmas vk) {A : LocalizedFrame vk} {J : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) : 0 < A.idealNorm J w :=
  (HasUniqueCenterIn.exists_toFun_eq_idealNorm_and_le L.standing_hypotheses (exists_hasUniqueCenterIn L.standing_hypotheses hw).choose_spec hJ).2.1

theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPrincipalization.SeminormPoint vk K'} {w w' : GlobalPrincipalization.SeminormPoint vk K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  rcases w with ⟨R, v⟩
  rcases w' with ⟨R', v'⟩
  rcases h with ⟨h1, hv⟩
  rcases h' with ⟨h1', hv'⟩
  simp only at h1 h1' hv hv'
  subst h1 h1'
  have : v = v' := funext fun f => (hv f).trans (hv' f).symm
  subst this
  rfl

theorem isCubeInOneVariable_of_isCube {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] [Unique ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) : IsCubeInOneVariable A B i (v default) (N default) := by
  have hr : Set.range (fun _ : Unit => v default) = Set.range v := by
    rw [Set.range_const, Set.range_unique]
  have hU : ∀ R : Subalgebra vk.integer A.K,
      (⋃ a : Unit, (fun f => i f / v default) '' idealPow A.F.π (N default) R) =
        ⋃ a : ι, (fun f => i f / v a) '' idealPow A.F.π (N a) R := by
    intro R
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨-, hx⟩; exact ⟨default, hx⟩
    · rintro ⟨a, hx⟩; rw [Unique.eq_default a] at hx; exact ⟨(), hx⟩
  refine ⟨fun _ => hc.pos default, hc.indep.comp (fun _ : Unit => (default : ι)) (fun _ _ _ => rfl),
    by rw [hr]; exact hc.gen, ?_, hc.π_eq, ?_, ?_⟩
  · rw [hc.X_eq]
    unfold cubeModelSpace
    simp only [hr, hU]
  · obtain ⟨σ, hσ⟩ := hc.wt
    refine ⟨σ.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique ι Unit)), fun l e f hf => ?_⟩
    have := hσ l (fun _ => e ()) f hf
    simp only [Fintype.prod_unique] at this ⊢
    convert this using 2
    funext b
    rcases h : σ b with x | x <;> simp [h]
  · exact List.Forall₂.imp (fun m m' h R' hR' =>
      ⟨fun p' hp' => let ⟨p, hp, hi⟩ := (h R' hR').1 p' hp'; ⟨p, hp, hi.1, fun _ => hi.2 default⟩,
       fun p hp => let ⟨p', hp', hi⟩ := (h R' hR').2 p hp; ⟨p', hp', hi.1, fun _ => hi.2 default⟩⟩)
      (hc.lifts : List.Forall₂ _ A.c.M B.c.M)

end OneVariableSlice

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
