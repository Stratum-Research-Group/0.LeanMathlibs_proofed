import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.GaussValuationCharacterization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.AlgebraicHenselian
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem finite_ext {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {K K₀ : IntermediateField k Ω}
    [Algebra.EssFiniteType k K] (hint : ∀ a ∈ K, IsIntegral K₀ a) :
    ∃ K₁ : IntermediateField K₀ Ω, FiniteDimensional K₀ K₁ ∧ ∀ a ∈ K, a ∈ K₁ := by
  obtain ⟨s, hs⟩ := IntermediateField.essFiniteType_iff.1 ‹Algebra.EssFiniteType k K›
  refine ⟨adjoin K₀ (s : Set Ω), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun a ha =>
      hint a (by rw [← hs]; exact subset_adjoin k _ ha)
  · intro a ha
    rw [← hs] at ha
    have : adjoin k (s : Set Ω) ≤ (adjoin K₀ (s : Set Ω)).restrictScalars k :=
      adjoin_le_iff.2 (fun z hz => subset_adjoin K₀ _ hz)
    exact this ha

theorem finite_over_base (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    FiniteOver p w C := by
  intro _ _ L r s hL hI x W hxL hWL hx hW
  let x' : Fin r → L := fun i => ⟨x i, hxL i⟩
  let W' : Fin s → L := fun l => ⟨W l, hWL l⟩
  have hv : ∀ c : C, restrictExtension w L (algebraMap C L c) = restrictChart w C c := fun _ => rfl
  have hx' : (∀ i, x' i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 →
      ∏ i, restrictExtension w L (x' i) ^ a i = restrictChart w C γ → a = 0 :=
    ⟨fun i h => hx.1 i (congrArg Subtype.val h), fun a γ hγ h => hx.2 a γ hγ h⟩
  have hW' : ∀ Q : MvPolynomial (Fin s) C,
      (∀ d, restrictChart w C (MvPolynomial.coeff d Q) ≤ 1) →
      (∃ d, restrictChart w C (MvPolynomial.coeff d Q) = 1) →
      restrictExtension w L (MvPolynomial.aeval W' Q) = 1 := by
    intro P h1 h2
    have := hW P h1 h2
    show w ((MvPolynomial.aeval W' P : L) : Ω) = 1
    rw [aeval_coe]; exact this
  have hind' : AlgebraicIndependent C (Sum.elim x W) := by
    have := (AbhyankarInequality.algebraicIndependent_union hv hx' hW').map' (f := L.val) Subtype.val_injective
    convert this using 1
    funext i; cases i <;> rfl
  have hn : Algebra.trdeg C L = ((r + s : ℕ) : Cardinal) := by
    have := AbhyankarInequality.trdeg_eq hI.2.2; simpa using this
  have hint := exists_transcendenceBasis hn (Sum.elim x W) (fun i => by cases i <;> simp <;> [exact hxL _; exact hWL _])
    hind' (by simp)
  rw [Set.Sum.elim_range] at hint
  set E := adjoin C (Set.range x ∪ Set.range W) with hE
  obtain ⟨K₁, hfin, hK₁⟩ := finite_ext (K := L) hint
  refine ⟨Module.finrank E K₁, fun b hb => ?_⟩
  have hbi : IsIntegral E b := hint b hb
  let b' : K₁ := ⟨b, hK₁ b hb⟩
  have hmp : minpoly E b = minpoly E b' :=
    minpoly.algebraMap_eq (algebraMap K₁ Ω).injective b'
  have hdeg : (minpoly E b).natDegree ≤ Module.finrank E K₁ := by
    haveI : Module.Free E K₁ := Module.Free.of_divisionRing E K₁
    rw [hmp]; exact minpoly.natDegree_le b'
  refine ⟨fun i => ((minpoly E b).coeff i : Ω), (minpoly E b).natDegree, fun i => ((minpoly E b).coeff i).2,
    minpoly.natDegree_pos hbi, hdeg, ?_, ?_⟩
  · show (((minpoly E b).coeff (minpoly E b).natDegree : E) : Ω) = 1
    rw [(minpoly.monic hbi).coeff_natDegree]; rfl
  have h0 := minpoly.aeval E b
  rw [aeval_eq_sum_range] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]; rfl

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
