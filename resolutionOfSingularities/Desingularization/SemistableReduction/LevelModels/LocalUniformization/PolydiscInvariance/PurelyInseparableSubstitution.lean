import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InverseFrobeniusBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u


section
variable {k Ω T : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field Ω] [Algebra k Ω] [CommRing T] [Algebra k T]

theorem map_eval₂_inclusion {M R : IntermediateField k Ω} (hMR : M ≤ R) (G : R →ₐ[k] T) (P : Polynomial M) (z : Ω)
    (hz : z ∈ R) : G (Polynomial.eval₂ (IntermediateField.inclusion hMR).toRingHom ⟨z, hz⟩ P) =
      (P.map (G.comp (IntermediateField.inclusion hMR)).toRingHom).eval (G ⟨z, hz⟩) := by
  rw [Polynomial.eval_map, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  rfl

theorem coe_eval₂_inclusion {M R : IntermediateField k Ω} (hMR : M ≤ R) (P : Polynomial M) (z : Ω) (hz : z ∈ R) :
    ((Polynomial.eval₂ (IntermediateField.inclusion hMR).toRingHom ⟨z, hz⟩ P : R) : Ω) = Polynomial.aeval z P := by
  rw [Polynomial.aeval_def, show ((Polynomial.eval₂ (IntermediateField.inclusion hMR).toRingHom ⟨z, hz⟩ P : R) : Ω) =
    R.val.toRingHom (Polynomial.eval₂ (IntermediateField.inclusion hMR).toRingHom ⟨z, hz⟩ P) from rfl,
    Polynomial.hom_eval₂]
  rfl

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (hR : η.R = ⊤) {σ : Type}
  [Fintype σ] (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ)
include hWeightedBoundProperties hR

theorem exists_substCompToPowerSeries_eq_C_add_X_pow (hTr : TranscendenceBasisExchange (k := k)) (hTay : ExistsBoundedTaylorMap vk) (ω : PowerSeriesHom vk K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) (hsep : IsSeparableAlgebraic vk ω)
    {e : ℕ} (v : Fin e → K) (hind : AlgebraicIndependent K (fun a => ω (v a))) :
    ∃ (n : ℕ) (c : σ → MvPowerSeries (Fin e) A.Ω) (hc : HasSubst c) (r : ℝ), 0 < r ∧
      (∀ i, constantCoeff (c i) = 0) ∧ (∀ i, IsBoundedOnPolydisc A.w (fun _ => r) (c i) 1) ∧
      ∀ j, substCompToPowerSeries hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) (deformationToBoundedSeries hWeightedBoundProperties η hR ω hfix (v j))) =
        C (deformedEmbedding hWeightedBoundProperties η hR A ω hfix (v j)) + X j ^ (ringExpChar A.Ω ^ n) := by
  classical
  obtain ⟨I, J, n, h1, h2, h3⟩ := hTr (imageBaseField hWeightedBoundProperties η hR A) (variableImage hWeightedBoundProperties η hR A) (fun j => deformedEmbedding hWeightedBoundProperties η hR A ω hfix (v j))
    (algebraicIndependent_variableImage hWeightedBoundProperties η hR A) (algebraicIndependent_deformedEmbedding hWeightedBoundProperties η hR A ω hfix v hind) (fun j => isSeparable_deformedEmbedding hWeightedBoundProperties η hR A ω hfix hsep (v j))
  set p := ringExpChar A.Ω with hp
  set Q := p ^ n with hQ
  have hQ0 : Q ≠ 0 := pow_ne_zero n (expChar_ne_zero A.Ω p)
  set K' := IntermediateField.adjoin k ((imageBaseField hWeightedBoundProperties η hR A : Set A.Ω) ∪ variableImage hWeightedBoundProperties η hR A '' I) with hK'
  set y : Fin e → A.Ω := fun j => deformedEmbedding hWeightedBoundProperties η hR A ω hfix (v j) with hy
  set β : Fin e → A.Ω := fun j => variableImage hWeightedBoundProperties η hR A (J j) ^ Q with hβ
  obtain ⟨ν, r₀, hr₀, hνc, hνK, hνy, hνb⟩ := hTay A.w A.top K' y β h1 h2
  have hβE : ∀ j, β j ∈ IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range y ∪ Set.range β) :=
    fun j => IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)
  set φ : Fin e → MvPowerSeries (Fin e) A.Ω := fun j =>
    map ((iterateFrobeniusEquiv A.Ω p n).symm : A.Ω →+* A.Ω) (ν ⟨β j, hβE j⟩ - C (β j)) with hφ
  have hφ0 : ∀ j, constantCoeff (φ j) = 0 := by
    intro j
    rw [hφ]
    show constantCoeff (map _ _) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, map_sub, hνc,
      constantCoeff_C, sub_self, map_zero]
  set c : σ → MvPowerSeries (Fin e) A.Ω := fun i => if h : i ∈ Iᶜ then φ (J.symm ⟨i, h⟩) else 0 with hcdef
  have hc0 : ∀ i, constantCoeff (c i) = 0 := by
    intro i; simp only [hcdef]; split_ifs
    · exact hφ0 _
    · exact map_zero _
  have hc : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hcJ : ∀ j, c (J j) = φ j := by
    intro j; simp only [hcdef, dif_pos (J j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hcI : ∀ i ∈ I, c i = 0 := by
    intro i hi; simp only [hcdef, dif_neg (fun h : i ∈ Iᶜ => h hi)]
  refine ⟨n, c, hc, r₀ ^ ((p ^ n : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos hr₀ _, hc0, fun i => ?_, ?_⟩
  · simp only [hcdef]; split_ifs
    · exact isBoundedOnPolydisc_map_iterateFrobeniusEquiv_symm hWeightedBoundProperties A.w A.top p n hr₀.le (hνb _)
    · exact isBoundedOnPolydisc_zero A.w A.top zero_le_one
  intro j
  set Θ : imageField hWeightedBoundProperties η hR A →ₐ[k] MvPowerSeries (Fin e) A.Ω :=
    (substCompToPowerSeries hWeightedBoundProperties η hR A c hc).comp (equivImageField hWeightedBoundProperties η hR A).symm.toAlgHom with hΘ
  have hΘb : ∀ F : boundedSeries hWeightedBoundProperties η hR σ, Θ ⟨boundedToAmbient hWeightedBoundProperties η hR A F, boundedToAmbient_mem_imageField hWeightedBoundProperties η hR A F⟩ =
      substCompToPowerSeries hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) F) := by
    intro F
    simp only [hΘ, AlgHom.comp_apply]
    congr 1
    exact equivImageField_symm_apply hWeightedBoundProperties η hR A (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) F)
  have hccΘ : ∀ z, constantCoeff (Θ z) = (z : A.Ω) := by
    intro z
    simp only [hΘ, AlgHom.comp_apply]
    rw [constantCoeff_substCompToPowerSeries hWeightedBoundProperties η hR A c hc hc0]
    conv_rhs => rw [← (equivImageField hWeightedBoundProperties η hR A).apply_symm_apply z]
    rfl
  set νE := ((expand Q hQ0).restrictScalars k).comp ν with hνE
  have hνEc : ∀ z, constantCoeff (νE z) = (z : A.Ω) := by
    intro z; simp only [hνE, AlgHom.comp_apply, AlgHom.restrictScalars_apply, constantCoeff_expand, hνc]
  set Cm : (⊤ : IntermediateField k A.Ω) →ₐ[k] MvPowerSeries (Fin e) A.Ω :=
    ((Algebra.ofId A.Ω (MvPowerSeries (Fin e) A.Ω)).restrictScalars k).comp (⊤ : IntermediateField k A.Ω).val
    with hCmdef
  have hCm : ∀ z, Cm z = C (z : A.Ω) := by
    intro z; simp [hCmdef, Algebra.ofId_apply, MvPowerSeries.algebraMap_apply]
  have hA : K' ≤ eqLocus (imageField hWeightedBoundProperties η hR A) ⊤ Θ Cm := by
    rw [hK', IntermediateField.adjoin_le_iff]
    rintro z (hz | ⟨i, hi, rfl⟩)
    · obtain ⟨f, rfl⟩ := (AlgHom.mem_fieldRange).1 hz
      refine ⟨boundedToAmbient_mem_imageField hWeightedBoundProperties η hR A (constRingHom (σ := σ) hWeightedBoundProperties η hR f), trivial, ?_⟩
      rw [hCm]
      show Θ ⟨boundedToAmbient hWeightedBoundProperties η hR A (constRingHom (σ := σ) hWeightedBoundProperties η hR f), _⟩ = _
      rw [hΘb, substCompToPowerSeries_C]; rfl
    · refine ⟨boundedToAmbient_mem_imageField hWeightedBoundProperties η hR A ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩, trivial, ?_⟩
      rw [hCm]
      show Θ ⟨boundedToAmbient hWeightedBoundProperties η hR A ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩, _⟩ = _
      rw [hΘb, substCompToPowerSeries_X, hcI i hi, add_zero]
  have hAfix : ∀ z (hz : z ∈ K'), ∃ h : z ∈ imageField hWeightedBoundProperties η hR A, Θ ⟨z, h⟩ = C z := by
    intro z hz
    obtain ⟨h1, _, e1⟩ := hA hz
    exact ⟨h1, e1.trans (hCm _)⟩
  have hB : ∀ l, ∃ h : β l ∈ imageField hWeightedBoundProperties η hR A, Θ ⟨β l, h⟩ = νE ⟨β l, hβE l⟩ := by
    intro l
    have hmem : variableImage hWeightedBoundProperties η hR A (J l) ∈ imageField hWeightedBoundProperties η hR A := boundedToAmbient_mem_imageField hWeightedBoundProperties η hR A ⟨X (J l), X_mem_boundedSeries hWeightedBoundProperties η hR _⟩
    refine ⟨pow_mem hmem Q, ?_⟩
    have e1 : (⟨β l, pow_mem hmem Q⟩ : imageField hWeightedBoundProperties η hR A) = (⟨_, hmem⟩ : imageField hWeightedBoundProperties η hR A) ^ Q := rfl
    have e2 : Θ ⟨_, hmem⟩ = C (variableImage hWeightedBoundProperties η hR A (J l)) + φ l := by
      show Θ ⟨boundedToAmbient hWeightedBoundProperties η hR A ⟨X (J l), X_mem_boundedSeries hWeightedBoundProperties η hR _⟩, _⟩ = _
      rw [hΘb, substCompToPowerSeries_X, hcJ]
    rw [e1, map_pow, e2, hQ, C_add_pow_expChar_pow p n]
    have e3 : map (iterateFrobenius A.Ω p n) (φ l) = ν ⟨β l, hβE l⟩ - C (β l) := by
      rw [hφ]
      simp only [MvPowerSeries.map_map]
      have : (iterateFrobenius A.Ω p n).comp ((iterateFrobeniusEquiv A.Ω p n).symm : A.Ω →+* A.Ω) = RingHom.id _ := by
        ext x; simp [← coe_iterateFrobeniusEquiv]
      rw [this, MvPowerSeries.map_id]; rfl
    rw [e3]
    simp only [hνE, AlgHom.comp_apply, AlgHom.restrictScalars_apply, map_sub, expand_C]
    change C (β l) + (expand Q hQ0 (ν _) - C (β l)) = expand Q hQ0 (ν _)
    ring
  have hC : IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range β) ≤ eqLocus (imageField hWeightedBoundProperties η hR A)
      (IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range y ∪ Set.range β)) Θ νE := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (hz | ⟨l, rfl⟩)
    · obtain ⟨h1, e1⟩ := hAfix z hz
      refine ⟨h1, IntermediateField.subset_adjoin k _ (Or.inl (Or.inl hz)), ?_⟩
      rw [e1]
      simp only [hνE, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
      rw [hνK z hz, expand_C]
    · obtain ⟨h1, e1⟩ := hB l
      exact ⟨h1, hβE l, e1⟩
  have hM0R : IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range β) ≤ imageField hWeightedBoundProperties η hR A :=
    fun m hm => (hC hm).fst
  have hM0E : IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range β) ≤
      IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range y ∪ Set.range β) :=
    fun m hm => (hC hm).snd.fst
  have hΦ : Θ.comp (IntermediateField.inclusion hM0R) = νE.comp (IntermediateField.inclusion hM0E) :=
    AlgHom.ext fun m => (hC m.2).snd.snd
  have hyR : y j ∈ imageField hWeightedBoundProperties η hR A := boundedToAmbient_mem_imageField hWeightedBoundProperties η hR A (deformationToBoundedSeries hWeightedBoundProperties η hR ω hfix (v j))
  have hyE : y j ∈ IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range y ∪ Set.range β) :=
    IntermediateField.subset_adjoin k _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have hsj := h3 j
  set h := minpoly (IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range β)) (y j ^ Q) with hh
  have hz1 : (h.map (Θ.comp (IntermediateField.inclusion hM0R)).toRingHom).eval (Θ ⟨y j ^ Q, pow_mem hyR Q⟩) = 0 := by
    rw [← map_eval₂_inclusion hM0R Θ h _ (pow_mem hyR Q)]
    have : Polynomial.eval₂ (IntermediateField.inclusion hM0R).toRingHom ⟨y j ^ Q, pow_mem hyR Q⟩ h = 0 :=
      Subtype.ext (by rw [coe_eval₂_inclusion, minpoly.aeval]; rfl)
    rw [this, map_zero]
  have hz2 : (h.map (Θ.comp (IntermediateField.inclusion hM0R)).toRingHom).eval (νE ⟨y j ^ Q, pow_mem hyE Q⟩) = 0 := by
    rw [hΦ, ← map_eval₂_inclusion hM0E νE h _ (pow_mem hyE Q)]
    have : Polynomial.eval₂ (IntermediateField.inclusion hM0E).toRingHom ⟨y j ^ Q, pow_mem hyE Q⟩ h = 0 :=
      Subtype.ext (by rw [coe_eval₂_inclusion, minpoly.aeval]; rfl)
    rw [this, map_zero]
  have hD : Θ ⟨y j ^ Q, pow_mem hyR Q⟩ = νE ⟨y j ^ Q, pow_mem hyE Q⟩ := by
    refine eq_of_eval_eq_zero_of_constantCoeff_eq _ hz1 hz2 (by rw [hccΘ, hνEc]) ?_
    rw [Polynomial.derivative_map, hΦ, ← map_eval₂_inclusion hM0E νE _ _ (pow_mem hyE Q), hνEc, coe_eval₂_inclusion]
    exact hsj.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hyy : Θ ⟨y j, hyR⟩ ^ Q = (C (y j) + X j ^ Q) ^ Q := by
    rw [← map_pow, show (⟨y j, hyR⟩ : imageField hWeightedBoundProperties η hR A) ^ Q = ⟨y j ^ Q, pow_mem hyR Q⟩ from rfl, hD]
    rw [show (⟨y j ^ Q, pow_mem hyE Q⟩ : IntermediateField.adjoin k ((K' : Set A.Ω) ∪ Set.range y ∪ Set.range β)) =
      ⟨y j, hyE⟩ ^ Q from rfl, map_pow]
    simp only [hνE, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
    rw [hνy j, map_add, expand_C, expand_X]
  have hfin := eq_of_pow_expChar_pow_eq p n hyy
  rw [← hfin]
  exact (hΘb (deformationToBoundedSeries hWeightedBoundProperties η hR ω hfix (v j))).symm

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
