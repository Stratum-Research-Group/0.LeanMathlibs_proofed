import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeGroupoid
namespace Desingularization.FunctorialResolution.KaehlerRank.TorusFromJetWeights
universe u

section

section

noncomputable section

private def diagonalCharacterPoint {R : Type u} [CommRing R] (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation R) {Λ : Type u} [CommRing Λ] (σ : R →+* Λ)
    (χ : Fin J.rank → Λˣ) (h1 : ∀ l, J.unitCoeff l ≠ 0 → χ l = 1)
    (hc : ∀ i j l, J.DegreesInRange i j → J.mulCoeff i j l ≠ 0 → χ l = χ i * χ j)
    (hf : ∀ i l, J.levelMap i l ≠ 0 → χ l = χ i) : J.BasisChange Λ where
  source := σ
  target := σ
  matrix := Matrix.diagonal fun i => (χ i : Λ)
  matrix_unitCoeff := Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (χ i).isUnit)
  matrix_degree := by
    intro s l h
    by_contra hne
    exact h (Matrix.diagonal_apply_ne _ (by rintro rfl; exact hne rfl))
  matrix_one := by
    intro s
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : J.unitCoeff s = 0
    · simp [h]
    · rw [h1 s h]
      simp
  matrix_mul := by
    intro i j hij s
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : J.mulCoeff i j s = 0
    · simp [h]
    · rw [hc i j s hij h, Units.val_mul]
  matrix_levelMap := by
    intro i s
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : J.levelMap i s = 0
    · simp [h]
    · rw [hf i s h]

private theorem has_torus_of_jet_weights_diagonal : _root_.Desingularization.FunctorialResolution.GoodSetups.HasTorusOfJetWeights.{u} := by
  intro k R _ _ _ J r wt hJ D _ u x hst hm
  have hχ : ∀ l i j, wt l = wt i + wt j →
      (∏ a, u a ^ ((wt l a : ℕ) : ℤ) : Dˣ) = (∏ a, u a ^ ((wt i a : ℕ) : ℤ)) * ∏ a, u a ^ ((wt j a : ℕ) : ℤ) := by
    intro l i j h
    rw [h, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finsupp.add_apply, Nat.cast_add, zpow_add]
  refine (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.points_of_jetBasisChangeIdeal_iff k R J D x).2
    ⟨diagonalCharacterPoint J (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource x) (fun i => ∏ a, u a ^ ((wt i a : ℕ) : ℤ)) (fun l hl => ?_)
      (fun i j l hij hl => hχ l i j (hJ.1 i j l hij hl)) (fun i l hl => ?_), rfl, hst, hm.symm⟩
  · simp only [hJ.2.1 l hl, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zpow_zero, Finset.prod_const_one]
  · simp only [hJ.2.2 i l hl]

end

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.has_torus_of_jet_weights : _root_.Desingularization.FunctorialResolution.GoodSetups.HasTorusOfJetWeights.{u} := has_torus_of_jet_weights_diagonal

end

end Desingularization.FunctorialResolution.KaehlerRank.TorusFromJetWeights
