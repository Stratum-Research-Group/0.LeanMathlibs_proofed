import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.SeparatingElement
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InverseChangeOfVariables
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {n j : ℕ}

lemma partialDeriv_map (φ : P →+* Q) (b : Fin j) (f : GlobalFrames.series j P) : pairing b (map φ f) = map φ (pairing b f) := by
  ext I
  rw [coeff_partialDeriv, coeff_map, coeff_map, coeff_partialDeriv, map_mul, map_natCast]

lemma jacobian_map (φ : P →+* Q) (F : Fin j → GlobalFrames.series j P) :
    GlobalFrames.jacobian (fun a => map φ (F a)) = map φ (GlobalFrames.jacobian F) := by
  unfold GlobalFrames.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [partialDeriv_map]

lemma norm_constantCoeff_map (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : GlobalFrames.series j P} (hf : GlobalFrames.IsLocallyConstant f) :
    GlobalFrames.IsLocallyConstant (map φ f) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    exact (map_ne_zero φ).2 hf.1
  · rw [coeff_map, constantCoeff_map, hφ, hφ]
    exact hf.2 I

lemma hasBoundedCoeffs_map (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    IsBounded (map φ f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hφ]; exact hC I⟩

lemma restrictToVars_comp_rename (hj : j ≤ n) (τ : Fin n → GlobalFrames.series n Q) (F : GlobalFrames.series j Q) :
    killCompl (baseEmbedding hj) (GlobalFrames.comparison τ (rename (baseEmbedding hj) F)) =
      GlobalFrames.comparison (fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))) F := by
  ext J
  rw [coeff_killCompl, coeff_comp, coeff_comp]
  have hmono : ∀ I' : Fin j →₀ ℕ, monomialSet (fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))) I' =
      killCompl (baseEmbedding hj) (monomialSet τ (Finsupp.embDomain (baseEmbedding hj) I')) := by
    intro I'
    simp only [monomialSet]
    rw [Finsupp.prod_embDomain]
    simp only [Finsupp.prod, map_prod, map_pow]
  simp_rw [hmono, coeff_killCompl]
  have hsupp : Function.support (fun I : Fin n →₀ ℕ => coeff I (rename (baseEmbedding hj) F) *
      coeff (Finsupp.embDomain (baseEmbedding hj) J) (monomialSet τ I)) ⊆
      Set.range (Finsupp.embDomain (baseEmbedding hj) : (Fin j →₀ ℕ) → Fin n →₀ ℕ) := by
    intro I hI
    by_contra h
    apply hI
    show coeff I (rename (baseEmbedding hj) F) * _ = 0
    rw [coeff_rename_eq_zero, zero_mul]
    rintro ⟨I', hI'⟩
    exact h ⟨I', by rw [Finsupp.embDomain_eq_mapDomain]; exact hI'⟩
  rw [← (Finsupp.embDomain_injective (baseEmbedding hj)).tsum_eq hsupp]
  simp only [coeff_embDomain_rename]

variable [IsUltrametricDist P] [CompleteSpace P]

theorem hasBoundedCoeffs_jacobian_comp {ρ : ℝ} {τ σ' : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hσ : ∀ a, IsBounded (σ' a))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    GlobalFrames.jacobian (fun a => GlobalFrames.comparison τ (σ' a)) = GlobalFrames.comparison τ (GlobalFrames.jacobian σ') * GlobalFrames.jacobian τ := by
  have hent : (Matrix.of fun a b => pairing b (GlobalFrames.comparison τ (σ' a))) =
      (Matrix.of fun a c => GlobalFrames.comparison τ (pairing c (σ' a))) * Matrix.of fun c b => pairing b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, pderiv_comp hτ hρ0 hρ1 (hσ a)]
    rfl
  unfold GlobalFrames.jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (bounded (Fin j) P) :=
    Matrix.of fun a c => ⟨pairing c (σ' a), isBounded_pderiv (hσ a) c⟩
  have h1 : (Matrix.of fun a c => pairing c (σ' a)).det = (bounded (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h1]
  show _ = comparisonHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]
  rfl

end

section

lemma le_norm_of_hom {k P Q : Type u} [Field k] [NormedField P] [NormedField Q] [Algebra k P]
    [Algebra k Q] (hP : AdditiveCurves.LargeAction k P) (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hac : IsAlgClosed Q) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q)
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) : AdditiveCurves.LargeAction k Q where
  ac := hac
  sph := hsph
  onto := hon
  unc := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension.valuation_map_eq i.toRingHom hi i.commutes hP.unc

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse
