import Desingularization.LogResolution.ContractionFlows.BaseMapJacobian
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {n j : ℕ}

lemma formalPartialDeriv_map (φ : P →+* Q) (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (map φ f) = map φ (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) := by
  ext I
  rw [coeff_formalPartialDeriv, coeff_map, coeff_map, coeff_formalPartialDeriv, map_mul, map_natCast]

lemma jacobian_map (φ : P →+* Q) (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => map φ (F a)) = map φ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [formalPartialDeriv_map]

lemma hasConstantNorm_map (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (map φ f) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    exact (map_ne_zero φ).2 hf.1
  · rw [coeff_map, constantCoeff_map, hφ, hφ]
    exact hf.2 I

lemma hasBoundedCoeffs_map (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hφ]; exact hC I⟩

lemma killCompl_comp_rename (hj : j ≤ n) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (rename (baseEmbedding hj) F)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))) F := by
  ext J
  rw [coeff_killCompl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  have hmono : ∀ I' : Fin j →₀ ℕ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))) I' =
      killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.embDomain (baseEmbedding hj) I')) := by
    intro I'
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
    rw [Finsupp.prod_embDomain]
    simp only [Finsupp.prod, map_prod, map_pow]
  simp_rw [hmono, coeff_killCompl]
  have hsupp : Function.support (fun I : Fin n →₀ ℕ => coeff I (rename (baseEmbedding hj) F) *
      coeff (Finsupp.embDomain (baseEmbedding hj) J) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I)) ⊆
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

theorem jacobian_comp_eq_mul {ρ : ℝ} {τ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' a))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ := by
  have hent : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a))) =
      (Matrix.of fun a c => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a))) * Matrix.of fun c b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hτ hρ0 hρ1 (hσ a)]
    rfl
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun a c => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ a) c⟩
  have h1 : (Matrix.of fun a c => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a)).det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  show _ = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]; rfl

end

section

lemma isLargeValuedField_of_isometry {k P Q : Type u} [Field k] [NormedField P] [NormedField Q] [Algebra k P]
    [Algebra k Q] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hac : IsAlgClosed Q) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q where
  ac := hac
  sph := hsph
  onto := hon
  triv c hc := by rw [← i.commutes, hi]; exact hP.triv c hc
  unc := by
    obtain ⟨S, hS, hG⟩ := hP.unc
    have hinj : Function.Injective i := i.toRingHom.injective
    refine ⟨i '' S, fun h => hS ?_, fun G hG0 => ?_⟩
    · have := h.preimage hinj
      rwa [Set.preimage_image_eq _ hinj] at this
    · let e : S ≃ i '' S := Equiv.Set.image i S hinj
      have h1 : MvPolynomial.rename e.symm G ≠ 0 := fun h0 =>
        hG0 (MvPolynomial.rename_injective _ e.symm.injective (by rw [h0, map_zero]))
      have h2 := hG _ h1
      have h3 : MvPolynomial.aeval (Subtype.val : (i '' S) → Q) G =
          i (MvPolynomial.aeval (Subtype.val : S → P) (MvPolynomial.rename e.symm G)) := by
        rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_rename]
        congr 2
        funext x
        exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
      rw [h3, hi]
      exact h2

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation
