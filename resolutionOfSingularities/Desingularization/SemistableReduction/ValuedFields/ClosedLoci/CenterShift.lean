import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ShiftSubstitution
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ}

lemma hasBoundedCoeffs_of_center {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContraction B η Ψ) (h : L) : IsBounded (Ψ h) := ⟨_, hΨ.contr h⟩

lemma supNorm_le_of_center {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContraction B η Ψ) (h : L) : supNorm (Ψ h) ≤ ‖η h‖ :=
  supNorm_le (norm_nonneg _) (hΨ.contr h)

lemma algebraMap_powerSeries_field (c : k) :
    algebraMap k (MvPowerSeries (Fin m) P) c = C (algebraMap k P c) := by
  rw [MvPowerSeries.algebraMap_apply]

variable [CompleteSpace P]

noncomputable def evalAtPoint {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContraction B η Ψ) {a : Fin m → P} (ha : ∀ l, ‖a l‖ < 1) :
    L →ₐ[k] P where
  toFun h := evalAt a (Ψ h)
  map_one' := by rw [map_one, eval_one]
  map_mul' x y := by rw [map_mul, eval_mul ha (hasBoundedCoeffs_of_center hΨ x) (hasBoundedCoeffs_of_center hΨ y)]
  map_zero' := by rw [map_zero, eval_zero]
  map_add' x y := by rw [map_add, eval_add ha (hasBoundedCoeffs_of_center hΨ x) (hasBoundedCoeffs_of_center hΨ y)]
  commutes' c := by
    show evalAt a (Ψ (algebraMap k L c)) = _
    rw [AlgHom.commutes, algebraMap_powerSeries_field, eval_C]

lemma evalAtPoint_apply {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContraction B η Ψ) {a : Fin m → P} (ha : ∀ l, ‖a l‖ < 1)
    (h : L) : evalAtPoint hΨ ha h = evalAt a (Ψ h) := rfl

lemma norm_evalAtPoint_sub {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContraction B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) (ha : ∀ l, ‖a l‖ < 1) (h : L) :
    ‖evalAt a (Ψ h) - η h‖ ≤ ‖η h‖ * ρ := by
  have := norm_eval_sub_const_le hρ0 hρ1.le hρ ha (hasBoundedCoeffs_of_center hΨ h) (norm_nonneg (η h))
    (fun I _ => hΨ.contr h I)
  rwa [hΨ.const h] at this

noncomputable def shiftHom {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContraction B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) : L →ₐ[k] MvPowerSeries (Fin m) P where
  toFun h := GlobalFrames.comparison (shift a) (Ψ h)
  map_one' := by rw [map_one, comp_one]
  map_mul' x y := by
    rw [map_mul, comp_mul (isAdmissible_shift hρ hρ1.le) hρ0 hρ1 (hasBoundedCoeffs_of_center hΨ x) (hasBoundedCoeffs_of_center hΨ y)]
  map_zero' := by rw [map_zero, comp_zero]
  map_add' x y := by
    rw [map_add, comp_add (isAdmissible_shift hρ hρ1.le) hρ0 hρ1 (hasBoundedCoeffs_of_center hΨ x) (hasBoundedCoeffs_of_center hΨ y)]
  commutes' c := by
    show GlobalFrames.comparison (shift a) (Ψ (algebraMap k L c)) = _
    rw [AlgHom.commutes, algebraMap_powerSeries_field, comp_C]

lemma shiftRingHom_apply {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContraction B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) (h : L) :
    shiftHom hΨ hρ0 hρ1 hρ h = GlobalFrames.comparison (shift a) (Ψ h) := rfl

theorem exists_series (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) (hP : LargeAction k P) {B : IntermediateField k L}
    {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContraction B η Ψ) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ < 1) : ∃ g : P ≃ₐ[k] P, MemValueGroup g ∧ ∀ h, g (η h) = evalAt a (Ψ h) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have := hP.ac
  let Q := evalAtPoint hΨ ha
  let S : Subfield P := (η : L →+* P).fieldRange
  let e0 : L →+* S := (η : L →+* P).rangeRestrictField
  have hinj : Function.Injective e0 := e0.injective
  have hsurj : Function.Surjective e0 := by
    rintro ⟨x, h, rfl⟩; exact ⟨h, rfl⟩
  let e : L ≃+* S := RingEquiv.ofBijective e0 ⟨hinj, hsurj⟩
  let σ' : S →+* P := (Q : L →+* P).comp (e.symm : S →+* L)
  have key : ∀ h, σ' (e h) = Q h := fun h => by simp [σ']
  have key2 : ∀ h, ((e h : S) : P) = η h := fun h => rfl
  obtain ⟨r, hr1, hr2⟩ := hL P hP.sph S σ' (by
    intro x hx
    obtain ⟨h, rfl⟩ := e.surjective x
    rw [key, key2]
    have hne : η h ≠ 0 := by
      intro h0; apply hx; exact Subtype.ext (by rw [key2]; exact h0)
    have h1 := norm_evalAtPoint_sub hΨ hρ0 hρ1 hρ ha h
    have h2 := norm_pos_iff.2 hne
    calc ‖Q h - η h‖ = ‖evalAt a (Ψ h) - η h‖ := rfl
      _ ≤ ‖η h‖ * ρ := h1
      _ < ‖η h‖ := by nlinarith)
  have hrη : ∀ h, r (η h) = evalAt a (Ψ h) := fun h => by
    have := hr2 (e h); rw [key] at this; exact this
  refine ⟨AlgEquiv.ofRingEquiv (f := r) (fun c => ?_), hr1, hrη⟩
  have h1 := hrη (algebraMap k L c)
  rw [AlgHom.commutes] at h1
  rw [h1, ← evalAtPoint_apply hΨ ha, AlgHom.commutes]

lemma isIso_of_mem_group {g : P ≃ₐ[k] P} (hg : MemValueGroup g) : iso (g : P →ₐ[k] P) := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

lemma center_shift {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContraction B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ)
    {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (hgη : ∀ h, g (η h) = evalAt a (Ψ h)) :
    IsContraction B ((g : P →ₐ[k] P).comp η) (shiftHom hΨ hρ0 hρ1 hρ) where
  const h := by
    rw [shiftRingHom_apply, constantCoeff_comp_shift, AlgHom.comp_apply, ← hgη]; rfl
  contr h I := by
    rw [shiftRingHom_apply, AlgHom.comp_apply, isIso_of_mem_group hg]
    have hA := isAdmissible_shift hρ hρ1.le
    exact (norm_coeff_le_supNorm (hasBoundedCoeffs_comp hA hρ0 hρ1.le (hasBoundedCoeffs_of_center hΨ h)) I).trans
      ((supNorm_comp_le hA hρ0 hρ1.le (hasBoundedCoeffs_of_center hΨ h)).trans (supNorm_le_of_center hΨ h))
  cst b hb := by
    rw [shiftRingHom_apply, hΨ.cst b hb, comp_C, AlgHom.comp_apply]
    congr 1
    have := hgη b
    rw [hΨ.cst b hb, eval_C] at this
    exact this.symm

lemma linearPart_shift {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContraction B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ)
    (ha : ∀ l, ‖a l‖ < 1) (y : Fin m → L) :
    linearPart (fun i => shiftHom hΨ hρ0 hρ1 hρ (y i)) = evalAt a (GlobalFrames.jacobian fun i => Ψ (y i)) := by
  rw [eval_jacobian _ (fun x => hasBoundedCoeffs_of_center hΨ _) ha]
  unfold linearPart
  congr 1
  ext i b
  simp only [Matrix.of_apply, shiftRingHom_apply, coeff_one_comp_shift ha (hasBoundedCoeffs_of_center hΨ _)]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism
