import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.ValuedFunctionFields
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.StandardCoordinateModel
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

theorem eq_of_forall_mem_ball {F : Type*} [Field F] {C : Subfield F} (v : Valuation F ℝ≥0) {M N : IntermediateField C F}
    (h : ∀ z, v z ≤ 1 → (z ∈ M ↔ z ∈ N)) : M = N := by
  ext z
  rcases le_total (v z) 1 with h1 | h1
  · exact h z h1
  · have h2 : v z⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
    rw [← inv_mem_iff (x := z) (H := M), ← inv_mem_iff (x := z) (H := N)]
    exact h _ h2

theorem valuation_fractionField_base {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) {n : ℕ} (τb : Fin n → tiltIntegers p w) : IsValuedFunctionFieldOverGround k (restrict w (baseField k τb)) := by
  classical
  refine ⟨IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (tauPow τb 0), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩, hG, ?_⟩
  obtain ⟨t, h0, h1⟩ := hG.2.1
  exact ⟨algebraMap k (baseField k τb) t, h0, h1⟩

theorem isValueIndependent_of_isResidueAlgIndependent (hA : RationalRankAddResidueTranscendenceDegreeLe.{u}) (hGB : ReductionImplications.UniformSemistableReductionOfGoodBasis.{u}) (hGS : ReductionImplications.AllHaveGoodSubfield.{u})
    (hBr : ReductionImplications.SemistableReductionOfDerivationBasis.{u}) : ReductionImplications.ValueBoundImplication.{u} := by
  intro _ hOwn p _ k _ _ Ω _ _ _ w _ hG K n τ E hV hτ hS τf hτf LLa hLLa
  have hc : PositiveCharacteristic.IsCompleteValuation w := MixedCharValuedField.complete (p := p)
  have hp : w (p : Ω) < 1 := MixedCharValuedField.wp_lt
  have hle : ∀ i, tiltFieldValuation p w (τf i) ≤ 1 := fun i => by rw [← norm_fracSharp, hτf]; exact (τ i).2.2
  choose τb hτb using fun i => integers_fracValuation.exists_of_le_one (hle i)
  have hsh : ∀ i, untilt p w (τb i) = (τ i : Ω) := fun i => by rw [← hτf i, ← hτb i, untiltField_algebraMap]
  have h0 : tauPow τb 0 = fun i => (τ i : Ω) := funext hsh
  obtain ⟨d₀, hd⟩ := (hGB p k Ω w hc hG hp K n τ E hS.1.le).1 hτ
  have hs : E ^ constantSeq p n * tiltToQuotient p w < 1 := by
    have h2 : (E ^ constantSeq p n * tiltToQuotient p w) ^ 2 < 1 := by rw [mul_pow, sqrtNormP_sq]; exact hS.2
    exact (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).1 h2
  have hd' : GoodBasisData w K (tauPow τb 0) E d₀ := h0 ▸ hd
  obtain ⟨h1, h2, -⟩ := hOwn p k Ω w hG K n τb E d₀ hd' hs
  have hK0K : baseField k τb ≤ K := adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hd'.mem i)
  let τ' : Fin n → ReductionImplications.valuationRing w (baseField k τb) := fun i =>
    ⟨τ i, by rw [← hsh i]; exact subset_adjoin k _ ⟨i, rfl⟩, (τ i).2.2⟩
  have hτ' : ReductionImplications.IsGoodBasis w E (baseField k τb) τ' :=
    hGS p k Ω w hc hG hp K (baseField k τb) n E τ τ' hτ (valuation_fractionField_base hG τb)
      (fun a ha => ⟨isSeparable_algebraMap (⟨a, hK0K ha⟩ : K), fun ε hε => ⟨a, hK0K ha, by simpa using hε⟩⟩)
      (fun _ => rfl)
  obtain ⟨d₁, hd₁⟩ := (hGB p k Ω w hc hG hp (baseField k τb) n τ' E hS.1.le).1 hτ'
  have hd₁' : GoodBasisData w (baseField k τb) (tauPow τb 0) E d₁ := by
    have : (fun i => ((τ' i : ReductionImplications.valuationRing w (baseField k τb)) : Ω)) = tauPow τb 0 := h0.symm
    exact this ▸ hd₁
  obtain ⟨k1, k2, k3⟩ := hOwn p k Ω w hG (baseField k τb) n τb E d₁ hd₁' hs
  obtain ⟨M, hM⟩ := hA p k Ω w K n τb E ⟨hG, hV, ⟨d₀, hd'⟩, hs, h1, h2, k1, k2, k3⟩
  have h3 := hBr p k Ω w hG K n τb E (fun i => by rw [hsh]; exact (τ i).2.1) h1 h2
  have e : (fun i => algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) (τb i)) = τf := funext hτb
  rw [e] at h3
  have hLL : LLa = lattice K τb := eq_of_forall_mem_ball (tiltFieldValuation p w) fun z hz => by rw [hLLa.ring z hz, h3.ring z hz]
  exact ⟨M, hLL ▸ hM⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
