import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.SliceAtWallPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace OneVariableSlices

theorem idealNorm_pos (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : 0 < A.idealNorm J w :=
  (HasUniqueCenter.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses (exists_hasUniqueCenter L.localResolutionHypotheses hw).choose_spec hJ).2.1

theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  rcases w with ⟨R, v⟩
  rcases w' with ⟨R', v'⟩
  rcases h with ⟨h1, hv⟩
  rcases h' with ⟨h1', hv'⟩
  simp only at h1 h1' hv hv'
  subst h1 h1'
  have hvv : v = v' := funext fun f => (hv f).trans (hv' f).symm
  subst hvv
  rfl

theorem isCubeOneVariable_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] [Unique ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) : IsCubeOneVariable A B i (v default) (N default) := by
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
    unfold monomialCube
    simp only [hr, hU]
  · obtain ⟨σ, hσ⟩ := hc.wt
    refine ⟨σ.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique ι Unit)), fun l e f hf => ?_⟩
    have key := hσ l (fun _ => e ()) f hf
    simp only [Fintype.prod_unique] at key ⊢
    convert key using 2
    funext b
    rcases h : σ b with x | x <;> simp [h]
  · exact List.Forall₂.imp (fun m m' h R' hR' =>
      ⟨fun p' hp' => let ⟨p, hp, hi⟩ := (h R' hR').1 p' hp'; ⟨p, hp, hi.1, fun _ => hi.2 default⟩,
       fun p hp => let ⟨p', hp', hi⟩ := (h R' hR').2 p hp; ⟨p', hp', hi.1, fun _ => hi.2 default⟩⟩)
      (hc.lifts : List.Forall₂ _ A.c.M B.c.M)

end OneVariableSlices

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
