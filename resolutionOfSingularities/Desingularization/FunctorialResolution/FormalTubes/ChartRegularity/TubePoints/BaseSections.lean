import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.JetIndices
import Desingularization.FunctorialResolution.FormalTubes.FittingPrimes.JacobianDeterminants
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
variable {κ : Type u} [Field κ] [Algebra k κ]

attribute [local instance] JetSetup.chartAlgebra JetSetup.tubeRingAlgebra

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) {g : Fin TA.embeddingData.codim → S.TubeRing i j} {Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords}

abbrev baseSection (θ : TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm →+* TA.embeddingData.completedChartPolynomials g Jm) (ηC : TA.embeddingData.completedChartPolynomials g Jm →+* HahnRing κ) :
    powerSubalgebra k Q.baseIdeal q →+* HahnRing κ :=
  (correctedPoint TA.embeddingData θ ηC).comp ((algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C)

abbrev jetValues (θ : TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm →+* TA.embeddingData.completedChartPolynomials g Jm) (ηC : TA.embeddingData.completedChartPolynomials g Jm →+* HahnRing κ) : Fin S.jetData.rank → HahnRing κ :=
  fun l => correctedPoint TA.embeddingData θ ηC (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))

variable {θ : TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm →+* TA.embeddingData.completedChartPolynomials g Jm} (hθ : TA.embeddingData.IsTaylorShift S.tubeLevel S.innerBound S.M g Jm θ)
  {ηC : TA.embeddingData.completedChartPolynomials g Jm →+* HahnRing κ} {η₁ : TA.embeddingData.fittingChartAt g Jm →+* HahnRing κ}
  (hC : ∀ a, ηC (algebraMap (TA.embeddingData.chartPolynomials g Jm) (TA.embeddingData.completedChartPolynomials g Jm) (MvPolynomial.C a)) = η₁ a)
include hθ hC

theorem norm_coordinate_sub_le {e : Fin TA.embeddingData.codim → HahnRing κ}
    (hX : ∀ l, ηC (algebraMap (TA.embeddingData.chartPolynomials g Jm) (TA.embeddingData.completedChartPolynomials g Jm) (MvPolynomial.X l)) = e l) (idx : Fin TA.embeddingData.numCoords) :
    hahnNorm (correctedPoint TA.embeddingData θ ηC (TA.embeddingData.coord idx) - η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) (TA.embeddingData.restriction (TA.embeddingData.coord idx)))) ≤
      hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) ^ S.M := by
  by_cases hi : idx ∈ Set.range Jm
  · obtain ⟨l, rfl⟩ := hi
    have h := correctedPoint_coordinate_mem_range TA.embeddingData hθ hC hX l
    have h' : correctedPoint TA.embeddingData θ ηC (TA.embeddingData.coord (Jm l)) - η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) (TA.embeddingData.restriction (TA.embeddingData.coord (Jm l)))) =
        η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter) ^ S.M * e l := by
      rw [h]; ring
    rw [h', hahnNorm_mul, FittingPrimes.hahnNorm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (hahnNorm_nonneg _) _) (hahnNorm_le_one _)
  · have h := correctedPoint_coordinate_of_not_mem_range TA.embeddingData hθ hC idx hi
    simp only [h, sub_self, hahnNorm_zero]
    exact pow_nonneg (hahnNorm_nonneg _) _

theorem norm_baseSection_sub_le (c : powerSubalgebra k Q.baseIdeal q) :
    hahnNorm (baseSection S TA θ ηC c - S.formalPointSectionValues (tubePoint S TA η₁) c) ≤ hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) := by
  rw [sectionCoordinate_tubePoint]
  obtain ⟨z, hz⟩ := exists_correctedPoint_eq_add_mul TA.embeddingData hθ hC (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c))
  show hahnNorm (correctedPoint TA.embeddingData θ ηC (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) - _) ≤ _
  rw [hz, add_sub_cancel_left, hahnNorm_mul]
  exact mul_le_of_le_one_right (hahnNorm_nonneg _) (hahnNorm_le_one _)

theorem isUnit_baseSection (ht1 : hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) < 1) :
    IsUnit (baseSection S TA θ ηC S.f) := by
  have hP : IsUnit (S.formalPointSectionValues (tubePoint S TA η₁) S.f) := S.isUnit_jetLift_f.map ((tubePoint S TA η₁).eval.comp (algebraMap A Q.bigradedAlgebra))
  rw [isUnit_iff_hahnNorm_eq_one] at hP ⊢
  have h1 := (norm_baseSection_sub_le S TA hθ hC S.f).trans_lt ht1
  refine le_antisymm (hahnNorm_le_one _) ?_
  have h2 := hahnNorm_add_le_max (baseSection S TA θ ηC S.f) (-(baseSection S TA θ ηC S.f - S.formalPointSectionValues (tubePoint S TA η₁) S.f))
  have e : baseSection S TA θ ηC S.f + -(baseSection S TA θ ηC S.f - S.formalPointSectionValues (tubePoint S TA η₁) S.f) = S.formalPointSectionValues (tubePoint S TA η₁) S.f := by
    ring
  rw [e, hP, hahnNorm_neg] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact h
  · exact absurd h (not_le.2 h1)

theorem baseSection_algebraMap (hk₁ : ∀ c : k, η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)
    (@algebraMap k (Q.Chart h₁ h₂) _ _ (JetSetup.chartAlgebra h₁ h₂) c)) = algebraMap k (HahnRing κ) c) (c : k) :
    baseSection S TA θ ηC (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (HahnRing κ) c := by
  have e1 : (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)) (MvPolynomial.C (algebraMap k (powerSubalgebra k Q.baseIdeal q) c)) =
      @algebraMap k (S.TubeRing i j) _ _ (S.tubeRingAlgebra i j) c := by
    rw [← MvPolynomial.algebraMap_apply]; rfl
  have h1 := hθ.1 c
  have h2 := eval_constantPolynomial TA.embeddingData ηC η₁ hC (@algebraMap k (S.TubeRing i j) _ _ (S.tubeRingAlgebra i j) c)
  have h3 : TA.embeddingData.restriction (@algebraMap k (S.TubeRing i j) _ _ (S.tubeRingAlgebra i j) c) =
      @algebraMap k (Q.Chart h₁ h₂) _ _ (JetSetup.chartAlgebra h₁ h₂) c := TA.embeddingData.restriction.commutes c
  show ηC ((θ.comp (algebraMap (S.TubeRing i j) _)) ((algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j))
    (MvPolynomial.C (algebraMap k (powerSubalgebra k Q.baseIdeal q) c)))) = _
  rw [e1, h1, h2, h3, hk₁]

theorem pointDistance_le {e : Fin TA.embeddingData.codim → HahnRing κ}
    (hX : ∀ l, ηC (algebraMap (TA.embeddingData.chartPolynomials g Jm) (TA.embeddingData.completedChartPolynomials g Jm) (MvPolynomial.X l)) = e l)
    (ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) (hG : IsUnit G.det)
    (hgm : S.groupMatrix ξ₁ = G) (hxv : S.xValues ξ₁ = Matrix.vecMul (jetValues S TA θ ηC) G)
    (hsg : ∀ c, S.baseMap ξ₁ c = baseSection S TA θ ηC c)
    (ht1 : hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) < 1) (hM : 1 ≤ S.M) :
    S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates (tubePoint S TA η₁)) (S.arcSectionValues ξ₁) (S.formalPointSectionValues (tubePoint S TA η₁)) ≤
      hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) ^ S.M := by
  have huu : ∀ l', S.arcCoordinates ξ₁ (Sum.inl l') = correctedPoint TA.embeddingData θ ηC (TA.embeddingData.coord (jetIndex S TA l')) := by
    intro l'
    show Matrix.vecMul (S.xValues ξ₁) (S.groupMatrix ξ₁)⁻¹ l' = _
    rw [hxv, hgm, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one, coordinate_jetIndex]
  have hτ : ∀ l', S.arcCoordinates ξ₁ (Sum.inr l') = correctedPoint TA.embeddingData θ ηC (TA.embeddingData.coord (parameterIndex S TA l')) := by
    intro l'
    show S.baseMap ξ₁ (S.etaleCoordinates l') = _
    rw [hsg, coordinate_parameterIndex]; rfl
  have bound : ∀ idx, hahnNorm (S.arcCoordinates ξ₁ idx - S.formalPointCoordinates (tubePoint S TA η₁) idx) ≤
      hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) ^ S.M := by
    rintro (l' | l')
    · rw [huu, tubePoint_jet]; exact norm_coordinate_sub_le S TA hθ hC hX _
    · rw [hτ, tubePoint_parameter]; exact norm_coordinate_sub_le S TA hθ hC hX _
  have hlt : hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) ^ S.M < 1 :=
    pow_lt_one₀ (hahnNorm_nonneg _) ht1 (by omega)
  unfold JetSetup.jetDistance
  rw [if_pos ⟨fun idx => residue_eq_of_norm_sub_lt_one ((bound idx).trans_lt hlt),
    fun c => by
      show residue (S.baseMap ξ₁ c) = _
      rw [hsg]; exact residue_eq_of_norm_sub_lt_one ((norm_baseSection_sub_le S TA hθ hC c).trans_lt ht1)⟩]
  exact Real.iSup_le bound (pow_nonneg (hahnNorm_nonneg _) _)

omit hθ hC in
theorem tubePoint_algebraMap (hk₁ : ∀ c : k, η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)
    (@algebraMap k (Q.Chart h₁ h₂) _ _ (JetSetup.chartAlgebra h₁ h₂) c)) = algebraMap k (HahnRing κ) c) (c : k) :
    (tubePoint S TA η₁).eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c := by
  have e : (tubePoint S TA η₁).eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) =
      η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c))) := rfl
  rw [e]; exact hk₁ c

omit hθ hC in
theorem tubePoint_shift (n n' : ℕ) (m' : K) (h : m' ∈ Q.piece (n, n' + 1)) :
    (tubePoint S TA η₁).eval (Q.generator (Q.piece_step n n' h)) =
      η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter) * (tubePoint S TA η₁).eval (Q.generator h) :=
  Desingularization.FunctorialResolution.JetTubes.JetSetup.pointOfChart_isParameter h₁ h₂ _ _ (by rw [RingHom.comp_apply]; exact congrArg (fun x => η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) x)) TA.fiberData_parameter.symm) n n' m' h

omit hθ hC in
theorem tubePoint_good (hk₁ : ∀ c : k, η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)
    (@algebraMap k (Q.Chart h₁ h₂) _ _ (JetSetup.chartAlgebra h₁ h₂) c)) = algebraMap k (HahnRing κ) c)
    (ht0 : 0 < hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)))
    (ht1 : hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) < 1) :
    S.IsGoodPoint (tubePoint S TA η₁) (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) :=
  ⟨tubePoint_algebraMap S TA hk₁, fun n n' m' h => tubePoint_shift S TA n n' m' h,
    S.isUnit_jetLift_f.map ((tubePoint S TA η₁).eval.comp (algebraMap A Q.bigradedAlgebra)), ht0, ht1⟩

end

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints
