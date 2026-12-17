import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PolydiscInvariance.AdjoinOtherCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.UnivariateSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_bot_one_add_X : HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (1 + X () : MvPowerSeries Unit K) := by
  intro d
  rw [map_add, coeff_one, coeff_X]
  refine Subalgebra.add_mem _ ?_ ?_ <;> split_ifs <;>
    first | exact Subalgebra.one_mem _ | exact Subalgebra.zero_mem _

theorem apply_eq_C_of_mem_adjoinOthers {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {i₀ : Fin j} (α : SeriesAlgHom k K Unit)
    (h0 : ∀ f ∈ K₀, α f = C f) (h1 : ∀ i, i ≠ i₀ → α (χ i) = C (χ i)) : ∀ f ∈ adjoinOthers K₀ χ i₀, α f = C f := by
  let T : Subfield K :=
    { carrier := {f | α f = C f}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb, map_mul]
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb, map_add]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_neg, ha, map_neg]
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at *
        by_cases h : a = 0
        · rw [h, inv_zero, map_zero, map_zero]
        · have e1 : α a⁻¹ * C a = 1 := by rw [← ha, ← map_mul, inv_mul_cancel₀ h, map_one]
          have e2 : (C a : MvPowerSeries Unit K) * C a⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ h, map_one]
          calc α a⁻¹ = α a⁻¹ * (C a * C a⁻¹) := by rw [e2, mul_one]
            _ = C a⁻¹ := by rw [← mul_assoc, e1, one_mul] }
  intro f hf
  rw [mem_adjoinOthers_iff] at hf
  have hle : (IntermediateField.adjoin K₀ (χ '' {i₀}ᶜ)).toSubfield ≤ T := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact h0 _ c.2
    · exact h1 a ha
  exact hle hf

theorem radiusPow_single (ρ : Unit → ℝ) (n : ℕ) : radiusPow ρ (Finsupp.single () n) = ρ () ^ n := by
  unfold radiusPow; exact Finsupp.prod_single_index (h := fun i m => ρ i ^ m) (pow_zero _)

theorem coeff_mul_pow_le_eval₂_adjoinOthers (hG : GaussExtensionProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K}
    (hV : IsPureTranscendentalExtension K₀.val χ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hv : η.R = ⊤) (i₀ : Fin j)
    (hT : ∃ q : LocalPresentation k K, IsInvariantUnderUnitPolydisc η q.τ ∧ IsCoordinateTorus K₀ χ i₀ q) (P : MvPolynomial Unit (adjoinOthers K₀ χ i₀)) (n : ℕ) :
    η.v ((MvPolynomial.coeff (Finsupp.single () n) P : adjoinOthers K₀ χ i₀) : K) * η.v (χ i₀) ^ n ≤
      η.v (MvPolynomial.eval₂ ((adjoinOthers K₀ χ i₀).val : adjoinOthers K₀ χ i₀ →+* K) (fun _ => χ i₀) P) := by
  obtain ⟨q, hqfix, hq⟩ := hT
  obtain ⟨α, hαfix, hα0, hαχ, hαχ'⟩ :=
    exists_isInvariantUnderUnitPolydisc_map_eq_mul hWeightedBoundProperties η hqfix hq (1 + X ()) hasCoeffsIn_bot_one_add_X (by simp)
  have hVB := isPureTranscendentalExtension_adjoinOthers hV i₀
  have hloc1 : IsLocalizationOf (⊤ : Subalgebra k (adjoinOthers K₀ χ i₀)) (restrict η hv (adjoinOthers K₀ χ i₀)).R := by
    rw [restrict_ring]
    exact ⟨le_rfl, fun x _ => ⟨x, trivial, 1, trivial, isUnitIn_one _, by simp⟩⟩
  have hloc2 : IsLocalizationOf (Algebra.adjoin k ((adjoinOthers K₀ χ i₀).val ''
      ((⊤ : Subalgebra k (adjoinOthers K₀ χ i₀)) : Set (adjoinOthers K₀ χ i₀)) ∪ Set.range (fun _ : Unit => χ i₀))) η.R := by
    rw [Algebra.coe_top, Set.image_univ, hv]
    refine ⟨le_top, fun x _ => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k
        (Set.range (adjoinOthers K₀ χ i₀).val ∪ Set.range (fun _ : Unit => χ i₀)) := by
      rw [hVB.2]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    by_cases h0 : s = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, isUnitIn_one _,
        by rw [h0, div_zero, zero_div]⟩
    · exact ⟨r, hr, s, hs, isUnitIn_top h0, rfl⟩
  have hGE := hG.ofTor (i := (adjoinOthers K₀ χ i₀).val) (v := fun _ : Unit => χ i₀)
    (η := restrict η hv (adjoinOthers K₀ χ i₀)) (η' := η) α ⊤ hVB
    (isRestriction_restrict η hv (adjoinOthers K₀ χ i₀)) hloc1 hloc2 (fun f => apply_eq_C_of_mem_adjoinOthers α hα0 hαχ' f f.2)
    (fun a => hαχ) hαfix
  have := hGE.2.2.2 P (fun d => trivial) (Finsupp.single () n)
  rwa [radiusPow_single, restrict_toFun] at this

end Desingularization.SemistableReduction.CubeTranslations.UnivariateSlices
