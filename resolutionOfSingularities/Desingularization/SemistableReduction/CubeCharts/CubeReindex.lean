import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem cubeExtensionSpace_reindex {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι ι' : Type}
    (i : K →ₐ[k] K') (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (v : ι → K') (N : ι → ℕ) (e : ι' ≃ ι) :
    cubeExtensionSpace i V π (fun a => v (e a)) (fun a => N (e a)) = cubeExtensionSpace i V π v N := by
  have h1 : Set.range (fun a => v (e a)) = Set.range v := e.surjective.range_comp v
  have h2 : ∀ R : Subalgebra k K, (⋃ a, (fun f => i f / v (e a)) '' powIdeal π (N (e a)) R) =
      ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) R := fun R =>
    e.surjective.iUnion_comp (fun a => (fun f => i f / v a) '' powIdeal π (N a) R)
  unfold cubeExtensionSpace
  simp only [h1, h2]

theorem isCube_reindex {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {v : ι → B.K} {N : ι → ℕ} (h : IsCube A B i v N) (e : ι' ≃ ι) (v' : ι' → B.K) (N' : ι' → ℕ)
    (hv : ∀ a, v' a = v (e a)) (hN : ∀ a, N' a = N (e a)) : IsCube A B i v' N' := by
  have hv' : v' = v ∘ e := funext hv
  have hN' : N' = N ∘ e := funext hN
  subst hv' hN'
  refine ⟨fun a => h.pos (e a), h.indep.comp e e.injective, ?_, ?_, h.π_eq, ?_, ?_⟩
  · rw [Set.range_comp, e.range_eq_univ, Set.image_univ]; exact h.gen
  · rw [h.X_eq]; exact (cubeExtensionSpace_reindex i A.F.X A.F.π v N e).symm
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
    unfold LiftsChain at hl ⊢
    refine hl.imp fun m m' hmm R' hR' => ⟨fun p' hp' => ?_, fun p hp => ?_⟩
    · obtain ⟨p, hp, hi⟩ := (hmm R' hR').1 p' hp'
      exact ⟨p, hp, hi.1, fun a => hi.2 (e a)⟩
    · obtain ⟨p', hp', hi⟩ := (hmm R' hR').2 p hp
      exact ⟨p', hp', hi.1, fun a => hi.2 (e a)⟩

theorem isCube_incl_of_bijOn_sdiff (Y : CubeSystem k) {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) {ι' : Type} [Fintype ι'] (f : ι' → Desingularization.Patching.Variable)
    (hfT : ∀ x, f x ∈ T) (hfS : ∀ x, f x ∉ S) (hinj : Function.Injective f)
    (hsurj : ∀ y ∈ T, y ∉ S → ∃ x, f x = y) (v' : ι' → (Y.A T).K) (N' : ι' → ℕ)
    (hv : ∀ x, v' x = Y.μ (f x) (hfT x)) (hN : ∀ x, N' x = varExponent (f x)) : IsCube (Y.A S) (Y.A T) (Y.i h) v' N' := by
  let g : ι' → ↥(T \ S) := fun x => ⟨f x, Finset.mem_sdiff.2 ⟨hfT x, hfS x⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj y.1 (Finset.mem_sdiff.1 y.2).1 (Finset.mem_sdiff.1 y.2).2
    exact ⟨x, Subtype.ext hx⟩
  exact isCube_reindex (Y.cube h) (Equiv.ofBijective g hg) v' N' (fun x => hv x) (fun x => hN x)

end Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
