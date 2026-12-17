import Desingularization.FunctorialResolution.FormalTubes.ArcNorms.JacobianNorms
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ArcNorms

open HahnNorm ArcApproximation

variable {κ : Type u} [Field κ] {k : Type u} [Field k] [Algebra k κ]
  {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B} {A : Type u} [CommRing A] [Algebra k A]

noncomputable def cramerEntry (E : EtaleCoordinateChart F A) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (l : Fin E.numCoords) (i : Fin E.codim) : A :=
  ∑ k, (E.jacobianMatrix g J).adjugate i k * E.derivation l (g k)

lemma cramerEntry_eq_det (E : EtaleCoordinateChart F A) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (l : Fin E.numCoords) (i : Fin E.codim) :
    cramerEntry E g J l i = (Matrix.of fun k j => E.derivation (Function.update (⇑J) i l j) (g k)).det := by
  unfold cramerEntry
  have h := Matrix.cramer_apply (E.jacobianMatrix g J) (fun k => E.derivation l (g k)) i
  rw [Matrix.cramer_eq_adjugate_mulVec] at h
  refine h.trans ?_
  congr 1
  ext a b
  rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
  split_ifs <;> rfl

lemma cramerEntry_mem_jacobianDets_or_eq_zero (E : EtaleCoordinateChart F A) {N : ℕ} (g : Fin E.codim → A) (hg : ∀ i, g i ∈ E.vanishingIdeal N) (J : Fin E.codim ↪ Fin E.numCoords)
    (l : Fin E.numCoords) (i : Fin E.codim) : cramerEntry E g J l i ∈ E.jacobianDets N ∨ cramerEntry E g J l i = 0 := by
  rw [cramerEntry_eq_det]
  by_cases hinj : Function.Injective (Function.update (⇑J) i l)
  · left
    exact ⟨g, hg, ⟨Function.update (⇑J) i l, hinj⟩, rfl⟩
  · right
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    exact Matrix.det_zero_of_column_eq hne (fun r => by simp only [Matrix.of_apply, hab])

lemma cramerEntry_apply_embedding (E : EtaleCoordinateChart F A) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (j i : Fin E.codim) :
    cramerEntry E g J (J j) i = if i = j then E.jacobianDet g J else 0 := by
  unfold cramerEntry
  calc _ = ∑ k, (E.jacobianMatrix g J).adjugate i k * E.jacobianMatrix g J k j := rfl
    _ = _ := by
      rw [← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [EtaleCoordinateChart.jacobianDet]

lemma setSupNorm_jacobianDets_le_fittingIdeal (hFJ : FittingIdealEqJacobian.{u}) (E : EtaleCoordinateChart F A) {N : ℕ} (hN : F.fittingExponent < N) (P' : HahnArc k κ B F.parameter) :
    setSupNorm (P'.toAlgHom.comp E.restriction) (E.jacobianDets N) ≤
      (letI := polynomialAlgebraOf (k := k) F.parameter
       _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm P' (fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension)) := by
  letI := polynomialAlgebraOf (k := k) F.parameter
  rw [supNorm_eq_setSupNorm]
  apply setSupNorm_le _ (setSupNorm_nonneg _ _)
  intro a ha
  have hmem : E.restriction a ∈ fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension ⊔ Ideal.span {F.parameter ^ N} := by
    rw [hFJ k B A F E N]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span ha))
  have h1 := hahnNorm_le_of_mem_sup P'.toAlgHom hmem
  rw [setSupNorm_span_singleton] at h1
  have hT : hahnNorm (P'.toAlgHom (F.parameter ^ N)) ≤ hahnNorm (P'.toAlgHom (F.parameter ^ F.fittingExponent)) := by
    rw [← pow_mul_pow_sub F.parameter hN.le, map_mul, hahnNorm_mul]
    exact mul_le_of_le_one_right (hahnNorm_nonneg _) (hahnNorm_le_one _)
  have h2 := hahnNorm_le_setSupNorm (f := P'.toAlgHom) F.9
  exact h1.trans (max_le le_rfl (hT.trans h2))

theorem newtonVector_first_order_approx (E : EtaleCoordinateChart F A) (y₀ y₁ : A →ₐ[k] HahnRing κ) (ht0 : y₀ E.parameter ≠ 0) (ht1 : hahnNorm (y₀ E.parameter) < 1)
    (hT : y₁ E.parameter = y₀ E.parameter) (hs : SameResidues y₀ y₁) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρt : ρ ≤ hahnNorm (y₀ E.parameter))
    (hw : ∀ l, hahnNorm (y₁ (E.coord l) - y₀ (E.coord l)) ≤ ρ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) {τ : ℝ} (hτ : 0 ≤ τ)
    (hg : ∀ k, hahnNorm (y₀ (g k)) ≤ τ) (i : Fin E.codim) :
    hahnNorm (y₁ (E.newtonVector g J i) - ∑ l, (y₁ (E.coord l) - y₀ (E.coord l)) * y₀ (cramerEntry E g J l i)) ≤ max τ (ρ ^ 2) := by
  set δ : Fin E.numCoords → HahnRing κ := fun l => y₁ (E.coord l) - y₀ (E.coord l) with hδ
  set M := (E.jacobianMatrix g J).adjugate with hM
  set L : Fin E.codim → HahnRing κ := fun r => ∑ l, δ l * y₀ (E.derivation l (g r)) with hL
  have hρ2 : 0 ≤ max τ (ρ ^ 2) := le_max_of_le_left hτ
  have hρ1 : ρ ≤ 1 := hρt.trans (hahnNorm_le_one _)
  have hLip := lipschitz_of_taylor E y₀ y₁ ht0 ht1 hT hs hρ hρt hw
  have hTay := taylor_remainder_bound E y₀ y₁ ht0 ht1 hT hs hρ hρt hw
  have hLn : ∀ r, hahnNorm (L r) ≤ ρ := fun r =>
    hahnNorm_sum_le _ _ hρ (fun l _ => by
      rw [hahnNorm_mul]
      exact mul_le_of_le_one_right (hahnNorm_nonneg _) (hahnNorm_le_one _) |>.trans (hw l))
  have key : y₁ (E.newtonVector g J i) - ∑ l, δ l * y₀ (cramerEntry E g J l i) =
      ∑ r, (y₁ (M i r) * y₀ (g r) + (y₁ (M i r) - y₀ (M i r)) * L r + y₁ (M i r) * (y₁ (g r) - y₀ (g r) - L r)) := by
    have e1 : y₁ (E.newtonVector g J i) = ∑ r, y₁ (M i r) * y₁ (g r) := by
      unfold EtaleCoordinateChart.newtonVector
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hM]
    have e2 : ∑ l, δ l * y₀ (cramerEntry E g J l i) = ∑ r, y₀ (M i r) * L r := by
      unfold cramerEntry
      simp only [map_sum, map_mul, Finset.mul_sum, hL, hM]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun l _ => by ring))
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [key]
  refine hahnNorm_sum_le _ _ hρ2 (fun r _ => ?_)
  refine (hahnNorm_add_le_max _ _).trans (max_le ((hahnNorm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · rw [hahnNorm_mul]
    exact (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)).trans ((hg r).trans (le_max_left _ _))
  · rw [hahnNorm_mul]
    refine (mul_le_mul (hLip _) (hLn r) (hahnNorm_nonneg _) hρ).trans ?_
    rw [← sq]
    exact le_max_right _ _
  · rw [hahnNorm_mul]
    exact (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)).trans ((hTay (g r)).trans (le_max_right _ _))

end ArcNorms
end Desingularization.FunctorialResolution.FormalTubes
