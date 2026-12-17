import Desingularization.SemistableReduction.CubeCharts.CubeReindex
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocalDominatingModels
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_reindex {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {v : ι → B.K} {N : ι → ℕ} (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (e : ι' ≃ ι) (v' : ι' → B.K) (N' : ι' → ℕ)
    (hv : ∀ a, v' a = v (e a)) (hN : ∀ a, N' a = N (e a)) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v' N' := by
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

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_of_bijOn_sdiff (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) {ι' : Type} [Fintype ι'] (f : ι' → Desingularization.Patching.Variable)
    (hfT : ∀ x, f x ∈ T) (hfS : ∀ x, f x ∉ S) (hinj : Function.Injective f)
    (hsurj : ∀ y ∈ T, y ∉ S → ∃ x, f x = y) (v' : ι' → (Y.A T).K) (N' : ι' → ℕ)
    (hv : ∀ x, v' x = Y.μ (f x) (hfT x)) (hN : ∀ x, N' x = varExponent (f x)) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube (Y.A S) (Y.A T) (Y.i h) v' N' := by
  let g : ι' → ↥(T \ S) := fun x => ⟨f x, Finset.mem_sdiff.2 ⟨hfT x, hfS x⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj y.1 (Finset.mem_sdiff.1 y.2).1 (Finset.mem_sdiff.1 y.2).2
    exact ⟨x, Subtype.ext hx⟩
  exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_reindex (Y.cube h) (Equiv.ofBijective g hg) v' N' (fun x => hv x) (fun x => hN x)

end Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
