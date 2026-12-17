import Desingularization.LogResolution.AdditivePolynomials.WeightEchelonBasisExistence
import Desingularization.LogResolution.AdditivePolynomials.LinearSubstitution
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem linearSubst_mul {R : Type u} [CommRing R] (g g' : Matrix (Fin m) (Fin m) R) :
    linearSubst (g * g') = (linearSubst g').comp (linearSubst g) := by
  apply MvPolynomial.algHom_ext; intro a
  simp only [linearSubst, aeval_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, algebraMap_eq]
  rw [Finset.sum_comm]; simp only [mul_assoc]

theorem linearSubst_mem_spanMap_of_forall_mem {κ R : Type u} [CommRing κ] [CommRing R] (φ₁ φ₂ : κ →+* R)
    (J : Set (MvPolynomial (Fin m) κ)) (B : Matrix (Fin m) (Fin m) R)
    (h : ∀ G ∈ J, linearSubst B (map φ₂ G) ∈ spanMap φ₁ J) : ∀ H ∈ spanMap φ₂ J, linearSubst B H ∈ spanMap φ₁ J := by
  intro H hH
  induction hH using Submodule.span_induction with
  | mem x hx => obtain ⟨G, hG, rfl⟩ := hx; exact h G hG
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem isLowerUnitriangular_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) : IsLowerUnitriangular (g.map f) :=
  ⟨fun a => by simp [hg.1 a], fun a l h => by simp [hg.2 a l h]⟩

theorem memUnitriangularStabilizer_map {κ R S : Type u} [CommRing κ] [CommRing R] [CommRing S] (φ : κ →+* R)
    (f : R →+* S) (J : Set (MvPolynomial (Fin m) κ)) (g : Matrix (Fin m) (Fin m) R)
    (hg : MemUnitriangularStabilizer φ J g) : MemUnitriangularStabilizer (f.comp φ) J (g.map f) := by
  refine ⟨isLowerUnitriangular_map f hg.1, linearSubst_mem_spanMap_of_forall_mem _ _ J _ fun G hG => ?_⟩
  rw [← map_map, ← map_linearSubst]
  exact map_mem_spanMap φ f J _ (hg.2 _ (Submodule.subset_span ⟨G, hG, rfl⟩))

theorem isLowerUnitriangular_mul {R : Type u} [CommRing R] {g h : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    (hh : IsLowerUnitriangular h) : IsLowerUnitriangular (g * h) := by
  constructor
  · intro a; rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hg.1, hh.1, one_mul]
    · intro b _ hb; rcases lt_or_gt_of_ne hb with hb | hb
      · rw [hh.2 b a hb, mul_zero]
      · rw [hg.2 a b hb, zero_mul]
    · simp
  · intro a l hal; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro b _
    rcases lt_or_ge a b with h1 | h1
    · rw [hg.2 a b h1, zero_mul]
    · rw [hh.2 b l (lt_of_le_of_lt h1 hal), mul_zero]

theorem memUnitriangularStabilizer_mul {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R)
    (J : Set (MvPolynomial (Fin m) κ)) {g h : Matrix (Fin m) (Fin m) R} (hg : MemUnitriangularStabilizer φ J g)
    (hh : MemUnitriangularStabilizer φ J h) : MemUnitriangularStabilizer φ J (g * h) :=
  ⟨isLowerUnitriangular_mul hg.1 hh.1, fun G hG => by rw [linearSubst_mul]; exact hh.2 _ (hg.2 _ hG)⟩

theorem isLowerTriangular_of_forall_lt_eq_zero {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R}
    (hg : ∀ a l, a < l → g a l = 0) : g.IsLowerTriangular := by
  intro i j hij; exact hg i j hij

theorem det_eq_one_of_isLowerUnitriangular {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    g.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular g (isLowerTriangular_of_forall_lt_eq_zero hg.2)]; simp [hg.1]

theorem inv_eq_adjugate_of_isLowerUnitriangular {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    g⁻¹ = g.adjugate := by
  rw [Matrix.inv_def, det_eq_one_of_isLowerUnitriangular hg, Ring.inverse_one, one_smul]

theorem mul_inv_eq_one_of_isLowerUnitriangular {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g (by rw [det_eq_one_of_isLowerUnitriangular hg]; exact isUnit_one)

theorem inv_mul_eq_one_of_isLowerUnitriangular {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (by rw [det_eq_one_of_isLowerUnitriangular hg]; exact isUnit_one)

theorem map_inv_of_isLowerUnitriangular {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) : (g⁻¹).map f = (g.map f)⁻¹ := by
  rw [inv_eq_adjugate_of_isLowerUnitriangular hg, inv_eq_adjugate_of_isLowerUnitriangular (isLowerUnitriangular_map f hg)]
  exact RingHom.map_adjugate f g

theorem isLowerUnitriangular_inv {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    IsLowerUnitriangular g⁻¹ := by
  have hu : IsUnit g.det := by rw [det_eq_one_of_isLowerUnitriangular hg]; exact isUnit_one
  letI := g.invertibleOfIsUnitDet hu
  have hb : (g⁻¹).BlockTriangular OrderDual.toDual :=
    Matrix.blockTriangular_inv_of_blockTriangular (isLowerTriangular_of_forall_lt_eq_zero hg.2)
  have hup : ∀ a l, a < l → g⁻¹ a l = 0 := fun a l h => hb h
  refine ⟨fun a => ?_, hup⟩
  have h1 := congrFun (congrFun (mul_inv_eq_one_of_isLowerUnitriangular hg) a) a
  rw [Matrix.mul_apply, Finset.sum_eq_single a, hg.1, one_mul] at h1
  · simpa using h1
  · intro b _ hb; rcases lt_or_gt_of_ne hb with hb | hb
    · rw [hup b a hb, mul_zero]
    · rw [hg.2 a b hb, zero_mul]
  · simp

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
