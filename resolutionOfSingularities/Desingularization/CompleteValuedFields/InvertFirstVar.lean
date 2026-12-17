import Desingularization.CompleteValuedFields.Homogenize

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Homogenization

theorem isFractionRing_of_injective_of_forall_eq_div {R F : Type u} [CommRing R] [IsDomain R] [Field F] (ψ : R →+* F)
    (hinj : Function.Injective ψ) (hsurj : ∀ z : F, ∃ a b, z = ψ a / ψ b) :
    @IsFractionRing R _ F _ ψ.toAlgebra := by
  let _ := ψ.toAlgebra
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 hinj
  exact IsFractionRing.of_field (R := R) (K := F) (surj := hsurj)

variable {e : ℕ} {κ : Type u} [Field κ] {F : Type u} [Field F]
  [Algebra (MvPolynomial (Fin (e + 1)) κ) F]

theorem invertFirstVarHom_X_zero : invertFirstVarHom e κ F (X 0) = (firstVar e κ F)⁻¹ := by
  simp [invertFirstVarHom, invertedFirstValues]

variable (hinj : Function.Injective (algebraMap (MvPolynomial (Fin (e + 1)) κ) F))
include hinj

theorem algebraMap_eq_invertFirstVarHom_div (P : MvPolynomial (Fin (e + 1)) κ) :
    algebraMap _ F P = invertFirstVarHom e κ F (homogenize P.totalDegree P) / invertFirstVarHom e κ F (X 0 ^ P.totalDegree) := by
  rw [map_pow, invertFirstVarHom_X_zero, inv_pow, div_inv_eq_mul, invertFirstVarHom_homogenize_mul_firstVar_pow hinj _ P le_rfl]

theorem exists_eq_invertFirstVarHom_div [IsFractionRing (MvPolynomial (Fin (e + 1)) κ) F] (z : F) :
    ∃ a b, z = invertFirstVarHom e κ F a / invertFirstVarHom e κ F b := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (e + 1)) κ) z
  refine ⟨homogenize a.totalDegree a * X 0 ^ b.totalDegree, homogenize b.totalDegree b * X 0 ^ a.totalDegree, ?_⟩
  rw [algebraMap_eq_invertFirstVarHom_div hinj a, algebraMap_eq_invertFirstVarHom_div hinj b, map_mul, map_mul, div_div_div_eq]
  ring

theorem isFractionRing_invertFirstVarHom [IsFractionRing (MvPolynomial (Fin (e + 1)) κ) F] :
    @IsFractionRing _ _ F _ (invertFirstVarHom e κ F).toAlgebra :=
  isFractionRing_of_injective_of_forall_eq_div _ (invertFirstVarHom_injective hinj) (exists_eq_invertFirstVarHom_div hinj)

theorem totalDegree_le_of_algebraMap_eq_mul_firstVar_pow (c P : MvPolynomial (Fin (e + 1)) κ) (N : ℕ)
    (h : algebraMap _ F c = invertFirstVarHom e κ F P * firstVar e κ F ^ N) : c.totalDegree ≤ N := by
  by_cases hc : c = 0
  · simp [hc]
  set M := P.totalDegree
  have h1 := algebraMap_homogenize hinj M P le_rfl
  have h2 : c * X 0 ^ M = X 0 ^ N * homogenize M P := by
    apply hinj
    rw [map_mul, map_mul, h1, h, map_pow, map_pow, ← firstVar]
    ring
  have h3 := congrArg MvPolynomial.totalDegree h2
  rw [totalDegree_mul_of_isDomain hc (pow_ne_zero _ (X_ne_zero _)), totalDegree_X_pow] at h3
  have h4 := (totalDegree_mul (X 0 ^ N) (homogenize M P)).trans
    (add_le_add (totalDegree_X_pow (R := κ) (0 : Fin (e + 1)) N).le (totalDegree_homogenize_le M P le_rfl))
  omega

theorem exists_monic_eval₂_inv_firstVar_pow_mul_eq_zero {L : Type u} [Field L] [Algebra F L] [Algebra (MvPolynomial (Fin (e + 1)) κ) L]
    [IsScalarTower (MvPolynomial (Fin (e + 1)) κ) F L] (m : ℕ) (x : L)
    (g : Polynomial (MvPolynomial (Fin (e + 1)) κ)) (hg : g.Monic) (hx : Polynomial.aeval x g = 0)
    (hdeg : ∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) :
    ∃ P : Polynomial (MvPolynomial (Fin (e + 1)) κ), P.Monic ∧
      Polynomial.eval₂ ((algebraMap F L).comp (invertFirstVarHom e κ F)) (algebraMap F L (firstVar e κ F ^ m)⁻¹ * x) P = 0 := by
  set G := g.map (algebraMap (MvPolynomial (Fin (e + 1)) κ) F)
  have hG : G.Monic := hg.map _
  have hGx : Polynomial.eval₂ (algebraMap F L) x G = 0 := by
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]; exact hx
  set S := Polynomial.scaleRoots G (firstVar e κ F ^ m)⁻¹
  have hS : S.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_scaleRoots,
      Polynomial.coeff_scaleRoots_natDegree]; exact hG
  have hSx := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap F L) (s := (firstVar e κ F ^ m)⁻¹) hGx
  have hlift : S ∈ Polynomial.lifts (invertFirstVarHom e κ F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hnd : G.natDegree = g.natDegree := hg.natDegree_map _
    refine ⟨homogenize ((g.natDegree - i) * m) (g.coeff i), ?_⟩
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hnd]
    have := invertFirstVarHom_homogenize_mul_firstVar_pow hinj _ (g.coeff i) (hdeg i)
    rw [← this, inv_pow, ← pow_mul, mul_comm m]
    field_simp [pow_ne_zero _ (firstVar_ne_zero hinj)]
  obtain ⟨P, hP, -, hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hS
  refine ⟨P, hPm, ?_⟩
  rw [← Polynomial.eval₂_map, hP]
  exact hSx

end Desingularization.NonarchimedeanAnalysis.Homogenization
