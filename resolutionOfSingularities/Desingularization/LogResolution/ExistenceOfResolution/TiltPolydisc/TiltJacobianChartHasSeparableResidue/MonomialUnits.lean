import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.EtaleDifferentials
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.Away.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.MonomialUnits
section
open KaehlerDifferential
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_map_prod_pow {S' Bx : Type*} [CommRing S'] [CommRing Bx] (g : S' →+* Bx) {n : ℕ} (t' : Fin n → S')
    (xs : Finset (Fin n)) (hxp : IsUnit (g (∏ l ∈ xs, t' l))) (e : Fin n → ℕ) (he : ∀ l, l ∉ xs → e l = 0) :
    IsUnit (g (∏ l, t' l ^ e l)) := by
  rw [map_prod]
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun l _ => ?_
  by_cases hl : l ∈ xs
  · rw [map_pow]
    exact (isUnit_of_dvd_unit (map_dvd g (Finset.dvd_prod_of_mem t' hl)) hxp).pow _
  · rw [he l hl, pow_zero, map_one]
    exact isUnit_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.span_eq_top {Λ S' B : Type u} [CommRing Λ] [CommRing S'] [CommRing B] [Algebra Λ S'] [Algebra Λ B]
    (β : S' →ₐ[Λ] B) (xp : S') {n : ℕ} (t' tΦ : Fin n → S')
    (hE : (MvPolynomial.aeval (R := Λ) t').toRingHom.FormallyEtale)
    (hsurj : ∀ b : B, ∃ y m : S', IsUnit (β m) ∧ β m * b = β y)
    (M : Matrix (Fin n) (Fin n) S')
    (hM : ∀ i, D ℤ S' (tΦ i) = ∑ k, M i k • D ℤ S' (t' k))
    (c₁ c₂ Del : S') (hdet : M.det * c₁ = Del * c₂)
    (hDel : IsUnit (algebraMap B (Localization.Away (β xp)) (β Del)))
    (hc₂ : IsUnit (algebraMap B (Localization.Away (β xp)) (β c₂))) :
    Submodule.span (Localization.Away (β xp)) (Set.range fun i =>
      D Λ (Localization.Away (β xp)) (algebraMap B _ (β (tΦ i)))) = ⊤ := by
  set Bx := Localization.Away (β xp)
  let g : S' →ₐ[Λ] Bx := (IsScalarTower.toAlgHom Λ B Bx).comp β
  have hgv : ∀ s, g s = algebraMap B Bx (β s) := fun _ => rfl
  have hg : ∀ y : Bx, ∃ s m : S', IsUnit (g m) ∧ g m * y = g s := by
    intro y
    obtain ⟨⟨b, ⟨c, hc⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (β xp)) y
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨y0, m, hm, hmb⟩ := hsurj b
    refine ⟨y0, m * xp ^ k, ?_, ?_⟩
    · rw [hgv, map_mul, map_mul, map_pow, map_pow]
      exact (hm.map _).mul ((IsLocalization.Away.algebraMap_isUnit (β xp)).pow k)
    · rw [hgv, hgv, map_mul, map_mul, map_pow, map_pow, mul_assoc]
      have h' : y * algebraMap B Bx (β xp ^ k) = algebraMap B Bx b := h
      rw [← map_pow, mul_comm (algebraMap B Bx (β xp ^ k)) y, h', ← map_mul, hmb]
  have htop := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.span_eq_top_of_etale t' g hE hg
  let _ : Algebra S' Bx := g.toRingHom.toAlgebra
  have : @IsScalarTower ℤ S' Bx Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun x => by simp
  have hD : ∀ s, KaehlerDifferential.map ℤ Λ S' Bx (D ℤ S' s) = D Λ Bx (g s) := fun s =>
    KaehlerDifferential.map_D ℤ Λ S' Bx s
  have hw : ∀ i, D Λ Bx (g (tΦ i)) = ∑ k, (M.map g) i k • D Λ Bx (g (t' k)) := by
    intro i
    rw [← hD, hM i, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, hD, Matrix.map_apply]
    exact (algebraMap_smul Bx (M i k) (D Λ Bx (g (t' k)))).symm
  have hdetu : IsUnit (M.map g).det := by
    have e1 : (M.map g).det = g M.det := (RingHom.map_det g.toRingHom M).symm
    rw [e1]
    have h2 : g M.det * g c₁ = g Del * g c₂ := by rw [← map_mul, hdet, map_mul]
    have h3 : IsUnit (g M.det * g c₁) := by
      rw [h2]
      exact hDel.mul hc₂
    exact isUnit_of_mul_isUnit_left h3
  rw [eq_top_iff, ← htop, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.mem_span_of_invertible_matrix (fun k => D Λ Bx (g (t' k))) (fun i => D Λ Bx (g (tΦ i)))
    (M.map g) hw hdetu k

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.MonomialUnits
