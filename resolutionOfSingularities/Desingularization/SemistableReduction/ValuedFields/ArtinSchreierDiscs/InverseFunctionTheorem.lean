import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.HigherOrderTerms
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.NonlinearPart
open MvPowerSeries

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma subst_inverse_eq {a b : σ → MvPowerSeries σ R} (ha : ∀ k, higherOrderTerms 1 (a k)) (hb : ∀ k, higherOrderTerms 1 (b k))
    (hab : ∀ k, subst b (a k) = X k) (f : MvPowerSeries σ R) : subst b (subst a f) = f := by
  rw [subst_comp_subst_apply (hasSubst_of_isHigherOrder ha) (hasSubst_of_isHigherOrder hb)]
  have : (fun s => subst b (a s)) = (X : σ → MvPowerSeries σ R) := funext hab
  rw [this, subst_self]; rfl

theorem bijective_of_inverse {a b : σ → MvPowerSeries σ R} (ha : ∀ k, higherOrderTerms 1 (a k)) (hb : ∀ k, higherOrderTerms 1 (b k))
    (hab : ∀ k, subst b (a k) = X k) (hba : ∀ k, subst a (b k) = X k) :
    Function.Bijective (fun f : MvPowerSeries σ R => subst a f) :=
  ⟨fun f g hfg => by
    have := congrArg (subst b) hfg
    simp only at this
    rwa [subst_inverse_eq ha hb hab, subst_inverse_eq ha hb hab] at this,
   fun f => ⟨subst b f, subst_inverse_eq hb ha hba f⟩⟩

theorem bijective_of_tangentMap_bijective (T : σ → MvPowerSeries σ R) (hT : ∀ k, higherOrderTerms 2 (T k - X k)) :
    (∀ k, higherOrderTerms 1 (T k)) ∧ Function.Bijective (fun f : MvPowerSeries σ R => subst T f) := by
  have hT1 : ∀ k, higherOrderTerms 1 (T k) := fun k => by
    have := isHigherOrder_add (isHigherOrder_mono (by norm_num) (hT k)) (isHigherOrder_X (R := R) k)
    simpa using this
  have hT0 : ∀ k, constantCoeff (T k) = 0 := fun k => (isHigherOrder_one_iff _).mp (hT1 k)
  have hTl : ∀ k l, coeff (Finsupp.single l 1) (T k) = (1 : Matrix σ σ R) k l := by
    intro k l
    have h := hT k (Finsupp.single l 1) (by simp)
    rw [map_sub, sub_eq_zero, coeff_X] at h
    rw [h, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [if_neg, if_neg hkl]
      intro h'; exact hkl (Finsupp.single_left_injective one_ne_zero h').symm
  obtain ⟨G, hG0, hGl, hGT⟩ := NilpotentInverse.exists_inv T 1 1 hT0 hTl (by simp)
  obtain ⟨H, hH0, -, hHG⟩ := NilpotentInverse.exists_inv G 1 1 hG0 hGl (by simp)
  have hG1 : ∀ k, higherOrderTerms 1 (G k) := fun k => (isHigherOrder_one_iff _).mpr (hG0 k)
  have hH1 : ∀ k, higherOrderTerms 1 (H k) := fun k => (isHigherOrder_one_iff _).mpr (hH0 k)
  have hTH : T = H := by
    funext k
    calc T k = subst H (subst G (T k)) := (subst_inverse_eq hG1 hH1 hHG (T k)).symm
      _ = subst H (X k) := by rw [hGT]
      _ = H k := subst_X (hasSubst_of_isHigherOrder hH1) k
  refine ⟨hT1, bijective_of_inverse hT1 hG1 hGT ?_⟩
  rw [hTH]; exact hHG

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms
