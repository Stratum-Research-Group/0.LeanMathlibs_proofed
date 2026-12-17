import Desingularization.SemistableReduction.TaylorPolydiscs.FiberHomogeneityTranslation
import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity

variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ}

lemma hasBoundedCoeffs_of_isContractivePolydiscMap {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContractivePolydiscMap B η Ψ) (h : L) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h) := ⟨_, hΨ.contr h⟩

lemma supNorm_le_norm_of_isContractivePolydiscMap {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractivePolydiscMap B η Ψ) (h : L) : Desingularization.NonarchimedeanAnalysis.supNorm (Ψ h) ≤ ‖η h‖ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΨ.contr h)

lemma algebraMap_mvPowerSeries_eq_C (c : k) :
    algebraMap k (MvPowerSeries (Fin m) P) c = C (algebraMap k P c) := by
  rw [MvPowerSeries.algebraMap_apply]

variable [CompleteSpace P]

noncomputable def evalAlgHom {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractivePolydiscMap B η Ψ) {a : Fin m → P} (ha : ∀ l, ‖a l‖ < 1) :
    L →ₐ[k] P where
  toFun h := Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ x) (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ x) (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ (algebraMap k L c)) = _
    rw [AlgHom.commutes, algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma evalAlgHom_apply {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractivePolydiscMap B η Ψ) {a : Fin m → P} (ha : ∀ l, ‖a l‖ < 1)
    (h : L) : evalAlgHom hΨ ha h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) := rfl

lemma norm_evalAt_sub_le {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractivePolydiscMap B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) (ha : ∀ l, ‖a l‖ < 1) (h : L) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) - η h‖ ≤ ‖η h‖ * ρ := by
  have key := norm_evalAt_sub_constantCoeff_le hρ0 hρ1.le hρ ha (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ h) (norm_nonneg (η h))
    (fun I _ => hΨ.contr h I)
  rwa [hΨ.const h] at key

noncomputable def translateAlgHom {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractivePolydiscMap B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) : L →ₐ[k] MvPowerSeries (Fin m) P where
  toFun h := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) (Ψ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  map_mul' x y := by
    rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (adm_translate hρ hρ1.le) hρ0 hρ1 (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ x) (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  map_add' x y := by
    rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (adm_translate hρ hρ1.le) hρ0 hρ1 (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ x) (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) (Ψ (algebraMap k L c)) = _
    rw [AlgHom.commutes, algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma translateAlgHom_apply {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractivePolydiscMap B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) (h : L) :
    translateAlgHom hΨ hρ0 hρ1 hρ h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) (Ψ h) := rfl

theorem exists_algEquiv_apply_eq_evalAt (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {B : IntermediateField k L}
    {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractivePolydiscMap B η Ψ) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ < 1) : ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have := hP.ac
  let Q := evalAlgHom hΨ ha
  let S : Subfield P := (η : L →+* P).fieldRange
  let e0 : L →+* S := (η : L →+* P).rangeRestrictField
  have hinj : Function.Injective e0 := e0.injective
  have hsurj : Function.Surjective e0 := by
    rintro ⟨x, h, rfl⟩
    exact ⟨h, rfl⟩
  let e : L ≃+* S := RingEquiv.ofBijective e0 ⟨hinj, hsurj⟩
  let σ' : S →+* P := (Q : L →+* P).comp (e.symm : S →+* L)
  have key : ∀ h, σ' (e h) = Q h := fun h => by simp [σ']
  have key2 : ∀ h, ((e h : S) : P) = η h := fun h => rfl
  obtain ⟨r, hr1, hr2⟩ := hL P hP.sph S σ' (by
    intro x hx
    obtain ⟨h, rfl⟩ := e.surjective x
    rw [key, key2]
    have hne : η h ≠ 0 := by
      intro h0
      apply hx
      exact Subtype.ext (by rw [key2]; exact h0)
    have h1 := norm_evalAt_sub_le hΨ hρ0 hρ1 hρ ha h
    have h2 := norm_pos_iff.2 hne
    calc ‖Q h - η h‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) - η h‖ := rfl
      _ ≤ ‖η h‖ * ρ := h1
      _ < ‖η h‖ := by nlinarith)
  have hrη : ∀ h, r (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) := fun h => by
    have h3 := hr2 (e h)
    rw [key] at h3
    exact h3
  refine ⟨AlgEquiv.ofRingEquiv (f := r) (fun c => ?_), hr1, hrη⟩
  have h1 := hrη (algebraMap k L c)
  rw [AlgHom.commutes] at h1
  rw [h1, ← evalAlgHom_apply hΨ ha, AlgHom.commutes]

lemma isIsometric_of_mem {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : IsIsometric (g : P →ₐ[k] P) := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

lemma isContractivePolydiscMap_comp_translateAlgHom {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContractivePolydiscMap B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ)
    {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (hgη : ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h)) :
    IsContractivePolydiscMap B ((g : P →ₐ[k] P).comp η) (translateAlgHom hΨ hρ0 hρ1 hρ) where
  const h := by
    rw [translateAlgHom_apply, constantCoeff_cmp_translate, AlgHom.comp_apply, ← hgη]; rfl
  contr h I := by
    rw [translateAlgHom_apply, AlgHom.comp_apply, isIsometric_of_mem hg]
    have hA := adm_translate hρ hρ1.le
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ h)) I).trans
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA hρ0 hρ1.le (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ h)).trans (supNorm_le_norm_of_isContractivePolydiscMap hΨ h))
  cst b hb := by
    rw [translateAlgHom_apply, hΨ.cst b hb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, AlgHom.comp_apply]
    congr 1
    have h4 := hgη b
    rw [hΨ.cst b hb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C] at h4
    exact h4.symm

lemma jacobianAtOrigin_translateAlgHom {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContractivePolydiscMap B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ)
    (ha : ∀ l, ‖a l‖ < 1) (y : Fin m → L) :
    jacobianAtOrigin (fun i => translateAlgHom hΨ hρ0 hρ1 hρ (y i)) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun i => Ψ (y i)) := by
  rw [evalAt_jac _ (fun x => hasBoundedCoeffs_of_isContractivePolydiscMap hΨ _) ha]
  unfold jacobianAtOrigin
  congr 1
  ext i b
  simp only [Matrix.of_apply, translateAlgHom_apply, coeff_single_one_cmp_translate ha (hasBoundedCoeffs_of_isContractivePolydiscMap hΨ _)]

end Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity
