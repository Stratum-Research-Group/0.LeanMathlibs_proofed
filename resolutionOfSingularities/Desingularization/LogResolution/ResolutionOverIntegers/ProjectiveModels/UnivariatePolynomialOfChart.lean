import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.IntegralMapToHomogeneousIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.DehomogenizationAwayCharts
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {N : ℕ} (i : Fin (N + 1)) {K : Type u} [Field K] [Algebra R K]
  (ρ : Away (totalDegreeGrading R N) (MvPolynomial.X i) →+* K)

noncomputable def dehomogenizeComp : MvPolynomial (Fin (N + 1)) R →+* K := ρ.comp (dehomogenize R N (X_mem_totalDegreeGrading_one R N i))

noncomputable def toUnivariatePolynomial : MvPolynomial (Fin (N + 1)) R →ₐ[R] MvPolynomial Unit K :=
  MvPolynomial.aeval fun m => MvPolynomial.C (dehomogenizeComp i ρ (MvPolynomial.X m)) * MvPolynomial.X ()

theorem toUnivariatePolynomial_mem (n : ℕ) (x : MvPolynomial (Fin (N + 1)) R) (hx : x ∈ totalDegreeGrading R N n) :
    toUnivariatePolynomial i ρ x ∈ univariateGrading R K n := by
  have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hx).aeval
    (fun m => MvPolynomial.C (dehomogenizeComp i ρ (MvPolynomial.X m)) * MvPolynomial.X ()) (n := 1)
    (fun m => MvPolynomial.isHomogeneous_C_mul_X _ _)
  rw [one_mul] at h
  exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 h

variable {i ρ} in
theorem evalOne_toUnivariatePolynomial (hK : ∀ r : R, algebraMap R K r = dehomogenizeComp i ρ (MvPolynomial.C r))
    (x : MvPolynomial (Fin (N + 1)) R) : evalOne (toUnivariatePolynomial i ρ x) = dehomogenizeComp i ρ x := by
  have : evalOne.comp (toUnivariatePolynomial i ρ).toRingHom = dehomogenizeComp i ρ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [toUnivariatePolynomial, hK]
    · intro m
      simp [toUnivariatePolynomial]
  exact congrArg (fun g : MvPolynomial (Fin (N + 1)) R →+* K => g x) this

theorem dehomogenizeComp_X : dehomogenizeComp i ρ (MvPolynomial.X i) = 1 := by
  simp [dehomogenizeComp, dehomogenize_self]

theorem toUnivariatePolynomial_X : toUnivariatePolynomial i ρ (MvPolynomial.X i) = MvPolynomial.X () := by
  simp [toUnivariatePolynomial, dehomogenizeComp_X]

variable {i ρ}

theorem dehomogenizeComp_eq_apply_awayMk {n : ℕ} {s : MvPolynomial (Fin (N + 1)) R} (hs : s ∈ totalDegreeGrading R N n) :
    dehomogenizeComp i ρ s = ρ (Away.mk (totalDegreeGrading R N) (X_mem_totalDegreeGrading_one R N i) n s (by simpa using hs)) := by
  simp only [dehomogenizeComp, RingHom.comp_apply, dehomogenize_eq_mk R N (X_mem_totalDegreeGrading_one R N i) hs]

theorem toUnivariatePolynomial_eq_C_mul_X_pow (hK : ∀ r : R, algebraMap R K r = dehomogenizeComp i ρ (MvPolynomial.C r)) {n : ℕ}
    {s : MvPolynomial (Fin (N + 1)) R} (hs : s ∈ totalDegreeGrading R N n) :
    toUnivariatePolynomial i ρ s = MvPolynomial.C (dehomogenizeComp i ρ s) * MvPolynomial.X () ^ n := by
  rw [eq_C_evalOne_mul_X_pow (toUnivariatePolynomial_mem i ρ n s hs), evalOne_toUnivariatePolynomial hK]

noncomputable abbrev imageOfChartVariable : homogeneousIntegralClosure (univariateGrading R K) (toUnivariatePolynomial i ρ).range :=
  toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ) (MvPolynomial.X i)

theorem imageOfChartVariable_mem : imageOfChartVariable (i := i) (ρ := ρ) ∈ homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range 1 :=
  (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)).2 (X_mem_totalDegreeGrading_one R N i)

theorem evalOne_imageOfChartVariable : evalOne ((imageOfChartVariable (i := i) (ρ := ρ) : homogeneousIntegralClosure (univariateGrading R K) (toUnivariatePolynomial i ρ).range) : MvPolynomial Unit K) = 1 := by
  simp [imageOfChartVariable, coe_toHomogeneousIntegralClosure, toUnivariatePolynomial_X]

theorem evalOne_imageOfChartVariable_ne_zero : evalOne ((imageOfChartVariable (i := i) (ρ := ρ) : homogeneousIntegralClosure (univariateGrading R K) (toUnivariatePolynomial i ρ).range) : MvPolynomial Unit K) ≠ 0 := by
  rw [evalOne_imageOfChartVariable]; exact one_ne_zero

theorem awayHomogeneousIntegralClosureToField_awayMap (hK : ∀ r : R, algebraMap R K r = dehomogenizeComp i ρ (MvPolynomial.C r))
    (a : Away (totalDegreeGrading R N) (MvPolynomial.X i)) :
    awayHomogeneousIntegralClosureToField evalOne_imageOfChartVariable_ne_zero (Away.map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (MvPolynomial.X i) a) = ρ a := by
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective (totalDegreeGrading R N) (X_mem_totalDegreeGrading_one R N i) a
  rw [Away.map_mk]
  have hs' : s ∈ totalDegreeGrading R N n := by simpa using hs
  have h := awayHomogeneousIntegralClosureToField_mk_mul_evalOne_pow imageOfChartVariable_mem evalOne_imageOfChartVariable_ne_zero n _ ((toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)).2 hs)
  rw [evalOne_imageOfChartVariable, one_pow, mul_one] at h
  have h2 : evalOne ((toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ) s : homogeneousIntegralClosure (univariateGrading R K) (toUnivariatePolynomial i ρ).range) : MvPolynomial Unit K) =
      ρ (Away.mk (totalDegreeGrading R N) (X_mem_totalDegreeGrading_one R N i) n s hs) := by
    rw [coe_toHomogeneousIntegralClosure, evalOne_toUnivariatePolynomial hK, dehomogenizeComp_eq_apply_awayMk hs']
  exact h.trans h2

theorem exists_mul_eq_mem_range_toUnivariatePolynomial (hK : ∀ r : R, algebraMap R K r = dehomogenizeComp i ρ (MvPolynomial.C r))
    (hGen : ∀ β : K, ∃ a b : Away (totalDegreeGrading R N) (MvPolynomial.X i), ρ b ≠ 0 ∧ β * ρ b = ρ a)
    (x : MvPolynomial Unit K) :
    ∃ a ∈ (toUnivariatePolynomial i ρ).range, ∃ a' ∈ (toUnivariatePolynomial i ρ).range, a' ≠ 0 ∧ a' * x = a := by
  classical
  induction x using MvPolynomial.induction_on with
  | C β =>
    obtain ⟨a, b, hb, hab⟩ := hGen β
    obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective (totalDegreeGrading R N) (X_mem_totalDegreeGrading_one R N i) a
    obtain ⟨n', s', hs'', rfl⟩ := Away.mk_surjective (totalDegreeGrading R N) (X_mem_totalDegreeGrading_one R N i) b
    have h1 : s ∈ totalDegreeGrading R N n := by simpa using hs
    have h2 : s' ∈ totalDegreeGrading R N n' := by simpa using hs''
    rw [← dehomogenizeComp_eq_apply_awayMk h1] at hab
    rw [← dehomogenizeComp_eq_apply_awayMk h2] at hb hab
    refine ⟨toUnivariatePolynomial i ρ (s * MvPolynomial.X i ^ n'), ⟨_, rfl⟩, toUnivariatePolynomial i ρ (s' * MvPolynomial.X i ^ n),
      ⟨_, rfl⟩, ?_, ?_⟩
    · rw [map_mul, map_pow, toUnivariatePolynomial_X, toUnivariatePolynomial_eq_C_mul_X_pow hK h2]
      exact mul_ne_zero (mul_ne_zero (by simpa using hb) (pow_ne_zero _ (MvPolynomial.X_ne_zero _)))
        (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
    · rw [map_mul, map_pow, toUnivariatePolynomial_X, toUnivariatePolynomial_eq_C_mul_X_pow hK h2, map_mul, map_pow, toUnivariatePolynomial_X, toUnivariatePolynomial_eq_C_mul_X_pow hK h1, ← hab,
        map_mul]
      ring
  | add p q hp hq =>
    obtain ⟨a₁, ha₁, b₁, hb₁, hb₁0, e₁⟩ := hp
    obtain ⟨a₂, ha₂, b₂, hb₂, hb₂0, e₂⟩ := hq
    refine ⟨a₁ * b₂ + b₁ * a₂, add_mem (mul_mem ha₁ hb₂) (mul_mem hb₁ ha₂), b₁ * b₂,
      mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
    rw [← e₁, ← e₂]; ring
  | mul_X p u hp =>
    obtain ⟨a₁, ha₁, b₁, hb₁, hb₁0, e₁⟩ := hp
    have hX : MvPolynomial.X u ∈ (toUnivariatePolynomial i ρ).range := ⟨MvPolynomial.X i, toUnivariatePolynomial_X (i := i) (ρ := ρ)⟩
    refine ⟨a₁ * MvPolynomial.X u, mul_mem ha₁ hX, b₁, hb₁, hb₁0, ?_⟩
    rw [← e₁]; ring

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
