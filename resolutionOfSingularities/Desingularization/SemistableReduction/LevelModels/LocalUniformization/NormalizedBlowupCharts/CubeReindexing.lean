import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeExtraVariables
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem cube_reindex_eq {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι ι' : Type}
    (i : K →ₐ[k] K') (V : ModelSpace vk K) (π : IdealSheaf vk K) (v : ι → K') (N : ι → ℕ) (e : ι' ≃ ι) :
    cubeModelSpace i V π (fun a => v (e a)) (fun a => N (e a)) = cubeModelSpace i V π v N := by
  have h1 : Set.range (fun a => v (e a)) = Set.range v := e.surjective.range_comp v
  have h2 : ∀ R : Subalgebra vk.integer K, (⋃ a, (fun f => i f / v (e a)) '' idealPow π (N (e a)) R) =
      ⋃ a, (fun f => i f / v a) '' idealPow π (N a) R := fun R =>
    e.surjective.iUnion_comp (fun a => (fun f => i f / v a) '' idealPow π (N a) R)
  unfold cubeModelSpace
  simp only [h1, h2]

theorem isCube_reindex {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {v : ι → B.K} {N : ι → ℕ} (h : IsCube A B i v N) (e : ι' ≃ ι) (v' : ι' → B.K) (N' : ι' → ℕ)
    (hv : ∀ a, v' a = v (e a)) (hN : ∀ a, N' a = N (e a)) : IsCube A B i v' N' := by
  have hv' : v' = v ∘ e := funext hv
  have hN' : N' = N ∘ e := funext hN
  subst hv' hN'
  refine ⟨fun a => h.pos (e a), h.indep.comp e e.injective, ?_, ?_, h.π_eq, ?_, ?_⟩
  · rw [Set.range_comp, e.range_eq_univ, Set.image_univ]; exact h.gen
  · rw [h.X_eq]; exact (cube_reindex_eq i A.F.X A.F.π v N e).symm
  · obtain ⟨σ, hσ⟩ := h.wt
    refine ⟨σ.trans (Equiv.sumCongr (Equiv.refl _) e.symm), fun l e' f hf => ?_⟩
    have hp : (∏ a, (v ∘ e) a ^ e' a) = ∏ a, v a ^ (e' (e.symm a)) := by
      rw [← e.prod_comp (fun a => v a ^ e' (e.symm a))]
      simp
    rw [hp]
    convert hσ l (fun a => e' (e.symm a)) f hf using 2
    funext b
    simp only [Equiv.trans_apply]
    rcases σ b with x | x <;> simp
  · have hl := h.lifts
    unfold LiftsFamilies at hl ⊢
    refine hl.imp fun m m' hmm R' hR' => ⟨fun p' hp' => ?_, fun p hp => ?_⟩
    · obtain ⟨p, hp, hi⟩ := (hmm R' hR').1 p' hp'
      exact ⟨p, hp, hi.1, fun a => hi.2 (e a)⟩
    · obtain ⟨p', hp', hi⟩ := (hmm R' hR').2 p hp
      exact ⟨p', hp', hi.1, fun a => hi.2 (e a)⟩

theorem isCube_of_injective_relabelling (Y : CubeSystem vk) {S T : Finset ValuationSpaceFamilies.VariableIndex} (h : S ⊆ T) {ι' : Type} [Fintype ι'] (f : ι' → ValuationSpaceFamilies.VariableIndex)
    (hfT : ∀ x, f x ∈ T) (hfS : ∀ x, f x ∉ S) (hinj : Function.Injective f)
    (hsurj : ∀ y ∈ T, y ∉ S → ∃ x, f x = y) (v' : ι' → (Y.A T).K) (N' : ι' → ℕ)
    (hv : ∀ x, v' x = Y.μ (f x) (hfT x)) (hN : ∀ x, N' x = variableBoundExponent (f x)) : IsCube (Y.A S) (Y.A T) (Y.i h) v' N' := by
  let g : ι' → ↥(T \ S) := fun x => ⟨f x, Finset.mem_sdiff.2 ⟨hfT x, hfS x⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj y.1 (Finset.mem_sdiff.1 y.2).1 (Finset.mem_sdiff.1 y.2).2
    exact ⟨x, Subtype.ext hx⟩
  exact isCube_reindex (Y.cube h) (Equiv.ofBijective g hg) v' N' (fun x => hv x) (fun x => hN x)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeExtraVariables
