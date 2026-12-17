import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.DilatationConditions
import Desingularization.FunctorialResolution.FormalTubes.DilatationUniversality
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open scoped TensorProduct

theorem dilatation_top : DilatationOfUnitIdeal.{u} := by
  intro A _ T n hn
  have hinv : IsLocalization.Away.invSelf T ∈ dilatation T ⊤ n := by
    unfold dilatation
    apply Algebra.subset_adjoin
    refine ⟨T ^ (n - 1), Submodule.mem_top, ?_⟩
    have h := IsLocalization.Away.mul_invSelf (S := Localization.Away T) T
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, map_pow, pow_succ, ← mul_assoc, ← mul_pow, h, one_pow, one_mul]
  rw [eq_top_iff]
  rintro x -
  obtain ⟨m, a, hx⟩ := IsLocalization.Away.surj (S := Localization.Away T) T x
  have hx' : x = algebraMap A _ a * IsLocalization.Away.invSelf T ^ m := by
    rw [← hx, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  rw [hx']
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ hinv m)

theorem dilatation_finitePresentation : DilatationFinitePresentation.{u} := by
  classical
  intro R A _ _ _ T W n hR hA
  haveI := hR
  haveI := hA
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨G, hG⟩ : W.FG := IsNoetherian.noetherian W
  have hD : dilatation T W n = Algebra.adjoin A
      ((fun w => algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n) ''
        (G : Set A)) := by
    apply le_antisymm
    · unfold dilatation
      apply Algebra.adjoin_le
      rintro x ⟨w, hw, rfl⟩
      rw [← hG] at hw
      refine Submodule.span_induction
        (p := fun w _ => algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n ∈
          Algebra.adjoin A
            ((fun w => algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n) ''
              (G : Set A))) ?_ ?_ ?_ ?_ hw
      · intro y hy
        exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
      · simp
      · intro y z _ _ hy hz
        rw [map_add, add_mul]
        exact add_mem hy hz
      · intro a y _ hy
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) hy
    · unfold dilatation
      apply Algebra.adjoin_mono
      rintro x ⟨w, hw, rfl⟩
      refine ⟨w, ?_, rfl⟩
      rw [← hG]
      exact Submodule.subset_span hw
  have hfg : (dilatation T W n).FG := by
    rw [hD]
    exact ⟨G.image _, by rw [Finset.coe_image]⟩
  haveI hA' : Algebra.FiniteType A (dilatation T W n) := (Subalgebra.fg_iff_finiteType _).1 hfg
  exact Algebra.FinitePresentation.of_finiteType.1 (Algebra.FiniteType.trans hA hA')

theorem nonempty_dilatation_away_equiv : DilatationCommutesWithLocalization.{u} := by
  intro R A _ _ _ T W n g
  haveI : Module.Flat A (Localization.Away g) := IsLocalization.flat _ (Submonoid.powers g)
  obtain ⟨e⟩ := dilatationFlatBaseChange A (Localization.Away g) T W n inferInstance
  let e₁ := IsLocalization.Away.tensorEquiv (S := dilatation T W n) (r := g)
    (A := Localization.Away g)
  exact ⟨((e₁.symm.restrictScalars A).trans
    ((Algebra.TensorProduct.comm A _ _).trans (e.restrictScalars A))).restrictScalars R⟩

end Desingularization.FunctorialResolution.FormalTubes
