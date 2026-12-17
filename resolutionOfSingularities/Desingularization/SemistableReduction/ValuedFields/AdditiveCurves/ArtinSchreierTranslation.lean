import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PowerSeriesTranslation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

abbrev baseAlgebra (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] := ↥(bounded (Fin j) P)

instance instCharPBaseAlgebra : CharP (baseAlgebra j P) p :=
  charP_of_injective_algebraMap (algebraMap P (baseAlgebra j P)).injective p

lemma comp_pow {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : GlobalFrames.series j P} (hf : IsBounded f) (n : ℕ) : GlobalFrames.comparison τ (f ^ n) = (GlobalFrames.comparison τ f) ^ n := by
  induction n with
  | zero => simp [comp_one]
  | succ n ih => rw [pow_succ, comp_mul hτ hρ0 hρ1 (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

noncomputable def uniformizer (hπ : ‖π‖ < 1) : baseAlgebra j P →+* baseAlgebra j P :=
  ((comparisonHom (isAdmissible_translation a π hπ.le) (norm_nonneg _) hπ).codRestrict (bounded (Fin j) P)
    (fun f => hasBoundedCoeffs_comp (isAdmissible_translation a π hπ.le) (norm_nonneg _) hπ.le f.2)).toRingHom

lemma translation_coe (hπ : ‖π‖ < 1) (f : baseAlgebra j P) : ((uniformizer a π hπ f : baseAlgebra j P) : GlobalFrames.series j P) = GlobalFrames.comparison (translation a π) f := rfl

lemma translation_iterate (hπ : ‖π‖ < 1) (n : ℕ) (f : baseAlgebra j P) :
    (((uniformizer a π hπ)^[n] f : baseAlgebra j P) : GlobalFrames.series j P) = (GlobalFrames.comparison (translation a π))^[n] (f : GlobalFrames.series j P) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', translation_coe, ih]

noncomputable def orderInUniformizer (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) : PrimeOrderData (baseAlgebra j P) p where
  T := uniformizer a π hπ
  π := algebraMap P (baseAlgebra j P) π
  D := fun f => algebraMap P (baseAlgebra j P) π⁻¹ * (uniformizer a π hπ f - f)
  hT := fun f => by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring
  hπ := fun x hx => by
    have : algebraMap P (baseAlgebra j P) π⁻¹ * (algebraMap P (baseAlgebra j P) π * x) = x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
    rw [← this, hx, mul_zero]
  Dπ := by
    have : uniformizer a π hπ (algebraMap P (baseAlgebra j P) π) = algebraMap P (baseAlgebra j P) π := by
      apply Subtype.ext; rw [translation_coe]
      show GlobalFrames.comparison (translation a π) (algebraMap P (GlobalFrames.series j P) π) = algebraMap P (GlobalFrames.series j P) π
      rw [algebraMap_powerSeries, comp_C]
    rw [this, sub_self, mul_zero]
  hp := fun f => by
    apply Subtype.ext
    rw [translation_iterate, iterate_comparison_translation a π hπ p f.2, CharP.cast_eq_zero, zero_mul]
    have : translation a (0 : P) = fun m => (X m : GlobalFrames.series j P) := by funext m; simp [translation]
    rw [this, comp_X_eq_self]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

lemma order_derivation (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) (f : baseAlgebra j P) :
    (orderInUniformizer (p := p) a π hπ0 hπ).D f = algebraMap P (baseAlgebra j P) π⁻¹ * (uniformizer a π hπ f - f) := rfl

lemma order_translation (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) (f : baseAlgebra j P) :
    (orderInUniformizer (p := p) a π hπ0 hπ).T f = uniformizer a π hπ f := rfl

noncomputable def heightFunction : baseAlgebra j P := ⟨X a, hasBoundedCoeffs_X a⟩

lemma derivation_X (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) : (orderInUniformizer (p := p) a π hπ0 hπ).D (heightFunction a) = 1 := by
  rw [order_derivation]
  apply Subtype.ext
  show C π⁻¹ * (GlobalFrames.comparison (translation a π) (X a) - X a) = 1
  rw [comp_X]; simp [translation, ← map_mul, inv_mul_cancel₀ hπ0]

def seriesRing (p : ℕ) (a : Fin j) (π : P) : Set (baseAlgebra j P) :=
  {x | ∃ G : GlobalFrames.series j P, IsBounded G ∧ (x : GlobalFrames.series j P) = subst (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) G}

lemma series_C (m : Fin j) : constantCoeff (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π m : GlobalFrames.series j P) = 0 := by
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier; split_ifs <;> simp [zero_pow hp.out.ne_zero]

lemma comparison_translation_artinSchreier (hπ : ‖π‖ < 1) (m : Fin j) :
    GlobalFrames.comparison (translation a π) (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π m) = Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π m := by
  have hA := isAdmissible_translation a π hπ.le
  have h0 := norm_nonneg π
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier
  by_cases h : m = a
  · subst h
    simp only [↓reduceIte]
    rw [comp_sub hA h0 hπ (hasBoundedCoeffs_pow (hasBoundedCoeffs_X m) p)
      (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m)), comp_pow hA h0 hπ (hasBoundedCoeffs_X m), comp_C_mul, comp_X]
    simp only [translation, if_true]
    rw [add_pow_char, ← map_pow]
    have : π ^ p = π ^ (p - 1) * π := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    rw [this, map_mul]; ring
  · simp only [h, ↓reduceIte]
    rw [comp_X]; simp [translation, h]

lemma range_le_ker (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) :
    ∀ r ∈ seriesRing p a π, (orderInUniformizer (p := p) a π hπ0 hπ).D r = 0 := by
  rintro r ⟨G, hG, hr⟩
  rw [order_derivation]
  have : uniformizer a π hπ r = r := by
    apply Subtype.ext
    rw [translation_coe, hr, ← comp_eq_subst (series_C a π),
      comp_comp (isAdmissible_translation a π hπ.le) (isAdmissible_mono (isAdmissible_series a hp.out.one_lt.le hπ.le) (norm_nonneg π))
        (norm_nonneg π) hπ hG]
    congr 1; funext m; exact comparison_translation_artinSchreier a π hπ m
  rw [this, sub_self, mul_zero]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

lemma factorial_ne_zero {m : ℕ} (hm : m < p) : ((m.factorial : ℕ) : P) ≠ 0 :=
  (PrimeOrderData.isUnit_factor (A := P) (p := p) hm).ne_zero

lemma coe_constant (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {m : ℕ} (hm : m < p) :
    (((orderInUniformizer (p := p) a π hπ0 hπ).leadingCoeff (heightFunction a) m : baseAlgebra j P) : GlobalFrames.series j P) =
      characteristicPolynomial a π m * C (((m.factorial : ℕ) : P)⁻¹) := by
  have hne := factorial_ne_zero (P := P) hm
  let u : (baseAlgebra j P)ˣ := ⟨((m.factorial : ℕ) : baseAlgebra j P), algebraMap P (baseAlgebra j P) (((m.factorial : ℕ) : P)⁻¹),
    by rw [← map_natCast (algebraMap P (baseAlgebra j P)), ← map_mul, mul_inv_cancel₀ hne, map_one],
    by rw [← map_natCast (algebraMap P (baseAlgebra j P)), ← map_mul, inv_mul_cancel₀ hne, map_one]⟩
  have hinv : Ring.inverse ((m.factorial : ℕ) : baseAlgebra j P) = algebraMap P (baseAlgebra j P) (((m.factorial : ℕ) : P)⁻¹) := by
    have : ((m.factorial : ℕ) : baseAlgebra j P) = (u : baseAlgebra j P) := rfl
    rw [this, Ring.inverse_unit]; rfl
  unfold PrimeOrderData.leadingCoeff PrimeOrderData.constantCoeff
  rw [hinv]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMap_powerSeries]
  congr 1
  unfold characteristicPolynomial
  rw [show (((∏ i ∈ Finset.range m, (heightFunction a - (i : baseAlgebra j P) * (orderInUniformizer (p := p) a π hπ0 hπ).π)) : baseAlgebra j P) :
      GlobalFrames.series j P) = ∏ i ∈ Finset.range m, (((heightFunction a - (i : baseAlgebra j P) * (orderInUniformizer (p := p) a π hπ0 hπ).π) :
        baseAlgebra j P) : GlobalFrames.series j P) from map_prod (bounded (Fin j) P).val _ _]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  show (X a : GlobalFrames.series j P) - ((i : baseAlgebra j P) : GlobalFrames.series j P) * (algebraMap P (GlobalFrames.series j P) π) = _
  rw [algebraMap_powerSeries, show ((i : baseAlgebra j P) : GlobalFrames.series j P) = C (i : P) from by
    rw [map_natCast]; rfl, ← map_mul]

lemma exists_solution (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) (x : baseAlgebra j P) :
    ∃ r : ℕ → baseAlgebra j P, (∀ i, r i ∈ seriesRing p a π) ∧
      x = ∑ i ∈ Finset.range p, r i * (orderInUniformizer (p := p) a π hπ0 hπ).leadingCoeff (heightFunction a) i := by
  have hA := isAdmissible_series (P := P) (p := p) a hp.out.one_lt.le hπ.le
  have hG := fun m => hasBoundedCoeffs_correctionSeq (p := p) a π hπ x.2 m
  have hGk : ∀ m, IsBounded (C (((m.factorial : ℕ) : P)) * secondSeries (p := p) a π (x : GlobalFrames.series j P) m) :=
    fun m => hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hG m)
  refine ⟨fun m => ⟨GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (C (((m.factorial : ℕ) : P)) * secondSeries (p := p) a π x m),
    hasBoundedCoeffs_comp hA le_rfl zero_le_one (hGk m)⟩, fun m => ⟨_, hGk m, comp_eq_subst (series_C a π) _⟩, ?_⟩
  apply Subtype.ext
  rw [show ((∑ i ∈ Finset.range p, _ : baseAlgebra j P) : GlobalFrames.series j P) = _ from map_sum (bounded (Fin j) P).val _ _]
  conv_lhs => rw [surjective (p := p) a π hπ x.2]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  show _ = ((_ : baseAlgebra j P) : GlobalFrames.series j P) * ((_ : baseAlgebra j P) : GlobalFrames.series j P)
  rw [coe_constant a π hπ0 hπ hm']
  show _ = GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (C (((m.factorial : ℕ) : P)) * secondSeries (p := p) a π x m) * _
  rw [comp_C_mul]
  have : C (((m.factorial : ℕ) : P)) * C (((m.factorial : ℕ) : P)⁻¹) = (1 : GlobalFrames.series j P) := by
    rw [← map_mul, mul_inv_cancel₀ (factorial_ne_zero hm'), map_one]
  calc GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (secondSeries (p := p) a π x m) * characteristicPolynomial a π m
      = C (((m.factorial : ℕ) : P)) * GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (secondSeries (p := p) a π x m) *
          (characteristicPolynomial a π m * C (((m.factorial : ℕ) : P)⁻¹)) := by
        rw [mul_comm (characteristicPolynomial a π m), ← mul_assoc, mul_assoc _ _ (C _), mul_comm (GlobalFrames.comparison _ _) (C _⁻¹)]
        rw [← mul_assoc, this, one_mul]
    _ = _ := rfl

theorem translation_inv (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) :
    GlobalFrames.comparison (translation a π) F = F ↔ ∃ G : GlobalFrames.series j P, IsBounded G ∧ F = subst (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) G := by
  set S := orderInUniformizer (p := p) a π hπ0 hπ
  constructor
  · intro hinv
    have hD : S.D ⟨F, hF⟩ = 0 := by
      rw [order_derivation]
      have : uniformizer a π hπ ⟨F, hF⟩ = ⟨F, hF⟩ := Subtype.ext (by rw [translation_coe]; exact hinv)
      rw [this, sub_self, mul_zero]
    exact S.inv_mem (range_le_ker a π hπ0 hπ) (derivation_X a π hπ0 hπ) (exists_solution a π hπ0 hπ) _ hD
  · rintro ⟨G, hG, rfl⟩
    have h := range_le_ker a π hπ0 hπ ⟨_, ?_⟩ ⟨G, hG, rfl⟩
    · have hT := S.shift_of_map h
      have := congrArg Subtype.val hT
      exact this
    · exact hF

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
