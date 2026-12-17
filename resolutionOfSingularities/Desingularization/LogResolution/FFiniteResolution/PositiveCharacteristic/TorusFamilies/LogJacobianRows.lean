import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BaseUnitsPDegree
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_single_C_mul_one_add_X {N : Type} [DecidableEq N] (a : K) (j₀ n : N) :
    coeff (Finsupp.single n 1) (C a * (1 + C 1 * X j₀) : MvPowerSeries N K) = if n = j₀ then a else 0 := by
  rw [coeff_C_mul, map_one, one_mul, map_add, coeff_X, coeff_one]
  have h1 : Finsupp.single n 1 ≠ (0 : N →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  simp only [h1, if_false, zero_add, Finsupp.single_left_inj one_ne_zero]
  split_ifs <;> simp

theorem coeff_single_C_add_X {N : Type} [DecidableEq N] (a : K) (j₀ n : N) :
    coeff (Finsupp.single n 1) (C a + C 1 * X j₀ : MvPowerSeries N K) = if n = j₀ then 1 else 0 := by
  rw [map_one, one_mul, map_add, coeff_X, coeff_C]
  have h1 : Finsupp.single n 1 ≠ (0 : N →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  simp only [h1, if_false, zero_add, Finsupp.single_left_inj one_ne_zero]

noncomputable def logJacobianRows {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) {σ : Type} (τ : K → MvPowerSeries σ K) :
    (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries σ K :=
  Sum.elim (fun i => C ((C'.e i : K)⁻¹) * τ (C'.e i)) (Sum.elim (fun i => τ (C'.y i)) (fun i => τ (C'.W i)))

theorem logJacobianRows_mul_jacobian_eq_ite (hPowerSeriesMapProperties : PowerSeriesMapProperties k) {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) {σ : Type} [Fintype σ]
    (τ : K → MvPowerSeries σ K) (τ₀ : K → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K) (hT : IsLogTaylorTranslation C' 1 τ₀)
    (g : σ → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K) (hg0 : ∀ j, constantCoeff (g j) = 0)
    (hsub : ∀ f, τ₀ f = subst g (τ f)) (n n' : Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) :
    ∑ j, coeff (Finsupp.single j 1) (logJacobianRows C' τ n) * coeff (Finsupp.single n' 1) (g j) = if n = n' then 1 else 0 := by
  have key : ∀ f, ∑ j, coeff (Finsupp.single j 1) (τ f) * coeff (Finsupp.single n' 1) (g j) =
      coeff (Finsupp.single n' 1) (τ₀ f) := by
    intro f; rw [hsub, (hPowerSeriesMapProperties.subst_lin (τ f) n' hg0).2]
  rcases n with i | i | i
  · have : ∑ j, coeff (Finsupp.single j 1) (logJacobianRows C' τ (Sum.inl i)) * coeff (Finsupp.single n' 1) (g j) =
        (C'.e i : K)⁻¹ * coeff (Finsupp.single n' 1) (τ₀ (C'.e i)) := by
      simp only [logJacobianRows, Sum.elim_inl, coeff_C_mul, mul_assoc, ← Finset.mul_sum, key]
    rw [this, hT.1 i, coeff_single_C_mul_one_add_X]
    have he := (C'.e i).ne_zero
    by_cases h : n' = Sum.inl i
    · subst h; simp [he]
    · have h' : ¬ (Sum.inl i = n') := fun h' => h h'.symm
      simp [h, h']
  · have : ∑ j, coeff (Finsupp.single j 1) (logJacobianRows C' τ (Sum.inr (Sum.inl i))) * coeff (Finsupp.single n' 1) (g j) =
        coeff (Finsupp.single n' 1) (τ₀ (C'.y i)) := by
      simp only [logJacobianRows, Sum.elim_inr, Sum.elim_inl, key]
    rw [this, hT.2.1 i, coeff_single_C_add_X]
    by_cases h : n' = Sum.inr (Sum.inl i)
    · subst h; simp
    · have h' : ¬ (Sum.inr (Sum.inl i) = n') := fun h' => h h'.symm
      simp [h, h']
  · have : ∑ j, coeff (Finsupp.single j 1) (logJacobianRows C' τ (Sum.inr (Sum.inr i))) * coeff (Finsupp.single n' 1) (g j) =
        coeff (Finsupp.single n' 1) (τ₀ (C'.W i)) := by
      simp only [logJacobianRows, Sum.elim_inr, key]
    rw [this, hT.2.2 i, coeff_single_C_add_X]
    by_cases h : n' = Sum.inr (Sum.inr i)
    · subst h; simp
    · have h' : ¬ (Sum.inr (Sum.inr i) = n') := fun h' => h h'.symm
      simp [h, h']
end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem exists_isUnitIn_det_logJacobianRows (hBase : SubalgebraSpecProperties k) (hPowerSeriesMapProperties : PowerSeriesMapProperties k) {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {πR : Set K}
    (C' : LogCoordinates R πR) {σ : Type} [Fintype σ]
    (τ : K → MvPowerSeries σ K) (τ₀ : K → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K) (hT : IsLogTaylorTranslation C' 1 τ₀)
    (g : σ → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K) (hg : HasZeroConstantCoeffIn R g)
    (hsub : ∀ f, τ₀ f = subst g (τ f)) (hrow : ∀ n, HasCoeffsIn R (logJacobianRows C' τ n))
    {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) (hs : Function.Injective s) :
    ∃ a : ι → σ, IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows C' τ (s i)))) := by
  have := hBase.loc_iff.mp hL
  let M : Matrix (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) σ R := Matrix.of fun n j => ⟨_, hrow n (Finsupp.single j 1)⟩
  let G : Matrix σ (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) R := Matrix.of fun j n => ⟨_, (hg j).1 (Finsupp.single n 1)⟩
  have hMG : M * G = 1 := by
    ext n n'
    have h := logJacobianRows_mul_jacobian_eq_ite hPowerSeriesMapProperties C' τ τ₀ hT g (fun j => (hg j).2) hsub n n'
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Subalgebra.coe_mul, M, G, Matrix.of_apply]
    rw [h]; split_ifs <;> simp
  obtain ⟨a, ha⟩ := exists_isUnit_det_submatrix_of_mul_eq_one M G hMG s hs
  refine ⟨a, ?_⟩
  have h1 := (hBase.isU_iff _).mpr ha
  have h2 := RingHom.map_det R.val.toRingHom (Matrix.of fun i l => M (s i) (a l))
  convert h1 using 1
  rw [show ((Matrix.of fun i l => M (s i) (a l)).det : K) = R.val.toRingHom (Matrix.of fun i l => M (s i) (a l)).det
    from rfl, h2]
  rfl
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
