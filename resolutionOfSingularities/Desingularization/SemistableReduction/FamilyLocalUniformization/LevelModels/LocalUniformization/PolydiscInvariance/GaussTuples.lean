import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.PullbackChartFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ImageSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω}

theorem normValuation_apply (z : Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z = ‖z‖₊ := rfl

theorem radiusPow_eq_prod {j : ℕ} (ρ : Fin j → ℝ) (d : Fin j →₀ ℕ) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow ρ d = ∏ i, ρ i ^ d i := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem trdeg_finite_of_essFiniteType (hK : Algebra.EssFiniteType k K) : Algebra.trdeg k K < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  exact lt_of_le_of_lt (by simpa using hle) Cardinal.natCast_lt_aleph0

theorem isGaussTuple_image_of_isIsometricEmbedding {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P)
    (hG : ∀ (F : MvPolynomial (Fin j) K₀) (d : Fin j →₀ ℕ),
      η.v ((F.coeff d : K₀) : K) * Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow (fun i => η.v (χ i)) d ≤ η.v (MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ F)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (K₀.map P).val (fun i => P (χ i)) (fun i => ‖P (χ i)‖₊) := by
  refine ⟨fun i => rfl, fun p d => ?_⟩
  set e : K₀ ≃ₐ[k] K₀.map P := IntermediateField.equivMap K₀ P
  have he : ∀ x : K₀.map P, P ((e.symm x : K₀) : K) = (x : Ω) := fun x => by
    have h1 : ((e (e.symm x) : K₀.map P) : Ω) = P ((e.symm x : K₀) : K) := rfl
    rw [← h1, e.apply_symm_apply]
  have hF := hG (p.map (e.symm : K₀.map P →+* K₀)) d
  rw [MvPolynomial.coeff_map, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.radiusPow_eq_prod] at hF
  have hcomp : (P : K →+* Ω).comp ((K₀.val : K₀ →+* K).comp (e.symm : K₀.map P →+* K₀)) =
      ((K₀.map P).val : K₀.map P →+* Ω) := by
    ext x; exact he x
  have hev : P (MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ (p.map (e.symm : K₀.map P →+* K₀))) =
      MvPolynomial.eval₂ ((K₀.map P).val : K₀.map P →+* Ω) (fun i => P (χ i)) p := by
    rw [MvPolynomial.eval₂_map]
    have h2 := MvPolynomial.eval₂_comp_left (P : K →+* Ω) ((K₀.val : K₀ →+* K).comp (e.symm : K₀.map P →+* K₀)) χ p
    rw [hcomp] at h2
    exact h2
  simp only [← hP.2] at hF
  rw [hev] at hF
  change ‖P ((e.symm (p.coeff d) : K₀) : K)‖ * _ ≤ _ at hF
  rw [he] at hF
  rw [← NNReal.coe_le_coe]
  push_cast
  exact hF

theorem isImageField_adjoinParams {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (hV : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsPurelyTranscendentalBy K₀.val χ) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))) := by
  intro z
  constructor
  · intro hz
    have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i)) ≤ P.fieldRange := by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, rfl⟩
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩; exact ⟨χ i, rfl⟩
    obtain ⟨f, hf⟩ := hle hz
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    have hf : f ∈ IntermediateField.adjoin k (Set.range K₀.val ∪ Set.range χ) := by
      rw [hV.2]; trivial
    have hmap : (IntermediateField.adjoin k (Set.range K₀.val ∪ Set.range χ)).map P ≤
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i)) := by
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with ⟨x, rfl⟩ | ⟨i, rfl⟩
      · exact (le_sup_left : K₀.map P ≤ _) ⟨x, x.2, rfl⟩
      · exact (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i)))
          (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    exact hmap ⟨f, hf, rfl⟩

theorem isAffineModel_imageSubalgebra {L : IntermediateField k Ω} (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (A : Subalgebra vk.integer K)
    (hfg : A.FG) (hle : ∀ f ∈ A, η.v f ≤ 1) (hfr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra A) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra hP A) := by
  classical
  refine ⟨?_, ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := hfg
    rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra_adjoin]
    exact ⟨s.image P, by rw [Finset.coe_image]⟩
  · rintro _ ⟨a, ha, rfl⟩
    have h1 := hle a ha
    rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.toFun_eq_normValuation_of_isIsometricEmbedding hP] at h1
    exact_mod_cast h1
  · obtain ⟨f, rfl⟩ := (hL z).1 hz
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr f
    exact ⟨P a, ⟨a, ha, rfl⟩, P b, ⟨b, hb, rfl⟩, map_div₀ P a b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact (hL _).2 ⟨a / b, map_div₀ P a b⟩

theorem algebraicIndependent_of_isGaussTuple {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {r : Fin j → ℝ≥0}
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K₀.val T r) (hr : ∀ i, r i ≠ 0) : AlgebraicIndependent K₀ T := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  ext d
  have h := hG.2 p d
  have hp' : MvPolynomial.eval₂ (K₀.val : K₀ →+* Ω) T p = 0 := by
    rw [MvPolynomial.aeval_def] at hp; exact hp
  rw [hp', map_zero] at h
  have hprod : (∏ i, r i ^ d i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hr i)
  have h0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (K₀.val (p.coeff d)) = 0 := by
    rcases mul_eq_zero.1 (le_antisymm h zero_le) with h1 | h1
    · exact h1
    · exact absurd h1 hprod
  rw [map_eq_zero] at h0
  simpa using h0
