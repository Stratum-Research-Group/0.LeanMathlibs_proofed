import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeriesTranslation
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

abbrev BoundedSeries (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] := ↥(Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)

instance instCharPBoundedSeries : CharP (BoundedSeries j P) p :=
  charP_of_injective_algebraMap (algebraMap P (BoundedSeries j P)).injective p

lemma comp_pow_of_isAdmissible {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f ^ n) = (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ^ n := by
  induction n with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  | succ n ih => rw [pow_succ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

noncomputable def translationHom (hπ : ‖π‖ < 1) : BoundedSeries j P →+* BoundedSeries j P :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (isAdmissible_translation a π hπ.le) (norm_nonneg _) hπ).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissible_translation a π hπ.le) (norm_nonneg _) hπ.le f.2)).toRingHom

lemma coe_translationHom (hπ : ‖π‖ < 1) (f : BoundedSeries j P) : ((translationHom a π hπ f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) f := rfl

lemma coe_translationHom_iterate (hπ : ‖π‖ < 1) (n : ℕ) (f : BoundedSeries j P) :
    (((translationHom a π hπ)^[n] f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π))^[n] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_translationHom, ih]

noncomputable def translationDifferenceOperator (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) : Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData (BoundedSeries j P) p where
  T := translationHom a π hπ
  π := algebraMap P (BoundedSeries j P) π
  D := fun f => algebraMap P (BoundedSeries j P) π⁻¹ * (translationHom a π hπ f - f)
  hT := fun f => by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring
  hπ := fun x hx => by
    have : algebraMap P (BoundedSeries j P) π⁻¹ * (algebraMap P (BoundedSeries j P) π * x) = x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
    rw [← this, hx, mul_zero]
  Dπ := by
    have : translationHom a π hπ (algebraMap P (BoundedSeries j P) π) = algebraMap P (BoundedSeries j P) π := by
      apply Subtype.ext; rw [coe_translationHom]
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
    rw [this, sub_self, mul_zero]
  hp := fun f => by
    apply Subtype.ext
    rw [coe_translationHom_iterate, comp_translation_iterate a π hπ p f.2, CharP.cast_eq_zero, zero_mul]
    have : translation a (0 : P) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by funext m; simp [translation]
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

lemma translationDifferenceOperator_D_eq (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) (f : BoundedSeries j P) :
    (translationDifferenceOperator (p := p) a π hπ0 hπ).D f = algebraMap P (BoundedSeries j P) π⁻¹ * (translationHom a π hπ f - f) := rfl

lemma translationDifferenceOperator_T_eq (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) (f : BoundedSeries j P) :
    (translationDifferenceOperator (p := p) a π hπ0 hπ).T f = translationHom a π hπ f := rfl

noncomputable def boundedX : BoundedSeries j P := ⟨X a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a⟩

lemma translationDifferenceOperator_D_boundedX (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) : (translationDifferenceOperator (p := p) a π hπ0 hπ).D (boundedX a) = 1 := by
  rw [translationDifferenceOperator_D_eq]
  apply Subtype.ext
  show C π⁻¹ * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) (X a) - X a) = 1
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; simp [translation, ← map_mul, inv_mul_cancel₀ hπ0]

def boundedSubstRange (p : ℕ) (a : Fin j) (π : P) : Set (BoundedSeries j P) :=
  {x | ∃ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G ∧ (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) G}

lemma constantCoeff_artinSchreierSubst (m : Fin j) : constantCoeff (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst; split_ifs <;> simp [zero_pow hp.out.ne_zero]

lemma comp_translation_artinSchreierSubst (hπ : ‖π‖ < 1) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π m) = Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π m := by
  have hA := isAdmissible_translation a π hπ.le
  have h0 := norm_nonneg π
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst
  by_cases h : m = a
  · subst h
    simp only [↓reduceIte]
    rw [comp_sub_of_admissible hA h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) p)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)), comp_pow_of_isAdmissible hA h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    simp only [translation, if_true]
    rw [add_pow_char, ← map_pow]
    have : π ^ p = π ^ (p - 1) * π := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    rw [this, map_mul]; ring
  · simp only [h, ↓reduceIte]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; simp [translation, h]

lemma differenceOperator_eq_zero_of_mem_boundedSubstRange (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) :
    ∀ r ∈ boundedSubstRange p a π, (translationDifferenceOperator (p := p) a π hπ0 hπ).D r = 0 := by
  rintro r ⟨G, hG, hr⟩
  rw [translationDifferenceOperator_D_eq]
  have : translationHom a π hπ r = r := by
    apply Subtype.ext
    rw [coe_translationHom, hr, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_artinSchreierSubst a π),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissible_translation a π hπ.le) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le (admissible_zero_artinSchreierSubst a hp.out.one_lt.le hπ.le) (norm_nonneg π))
        (norm_nonneg π) hπ hG]
    congr 1; funext m; exact comp_translation_artinSchreierSubst a π hπ m
  rw [this, sub_self, mul_zero]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

lemma natCast_factorial_ne_zero_of_lt {m : ℕ} (hm : m < p) : ((m.factorial : ℕ) : P) ≠ 0 :=
  (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) hm).ne_zero

lemma coe_translationDifferenceOperator_b_boundedX (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {m : ℕ} (hm : m < p) :
    (((translationDifferenceOperator (p := p) a π hπ0 hπ).fallingBinomial (boundedX a) m : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      fallingProduct a π m * C (((m.factorial : ℕ) : P)⁻¹) := by
  have hne := natCast_factorial_ne_zero_of_lt (P := P) hm
  let u : (BoundedSeries j P)ˣ := ⟨((m.factorial : ℕ) : BoundedSeries j P), algebraMap P (BoundedSeries j P) (((m.factorial : ℕ) : P)⁻¹),
    by rw [← map_natCast (algebraMap P (BoundedSeries j P)), ← map_mul, mul_inv_cancel₀ hne, map_one],
    by rw [← map_natCast (algebraMap P (BoundedSeries j P)), ← map_mul, inv_mul_cancel₀ hne, map_one]⟩
  have hinv : Ring.inverse ((m.factorial : ℕ) : BoundedSeries j P) = algebraMap P (BoundedSeries j P) (((m.factorial : ℕ) : P)⁻¹) := by
    have : ((m.factorial : ℕ) : BoundedSeries j P) = (u : BoundedSeries j P) := rfl
    rw [this, Ring.inverse_unit]; rfl
  unfold Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.fallingBinomial Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.fallingProduct
  rw [hinv]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
  congr 1
  unfold fallingProduct
  rw [show (((∏ i ∈ Finset.range m, (boundedX a - (i : BoundedSeries j P) * (translationDifferenceOperator (p := p) a π hπ0 hπ).π)) : BoundedSeries j P) :
      Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∏ i ∈ Finset.range m, (((boundedX a - (i : BoundedSeries j P) * (translationDifferenceOperator (p := p) a π hπ0 hπ).π) :
        BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from map_prod (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  show (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π) = _
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, show ((i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (i : P) from by
    rw [map_natCast]; rfl, ← map_mul]

lemma exists_eq_sum_boundedSubstRange_mul_b (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) (x : BoundedSeries j P) :
    ∃ r : ℕ → BoundedSeries j P, (∀ i, r i ∈ boundedSubstRange p a π) ∧
      x = ∑ i ∈ Finset.range p, r i * (translationDifferenceOperator (p := p) a π hπ0 hπ).fallingBinomial (boundedX a) i := by
  have hA := admissible_zero_artinSchreierSubst (P := P) (p := p) a hp.out.one_lt.le hπ.le
  have hG := fun m => isBounded_limitCoeff (p := p) a π hπ x.2 m
  have hGk : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (C (((m.factorial : ℕ) : P)) * limitCoeff (p := p) a π (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m) :=
    fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hG m)
  refine ⟨fun m => ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (C (((m.factorial : ℕ) : P)) * limitCoeff (p := p) a π x m),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (hGk m)⟩, fun m => ⟨_, hGk m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_artinSchreierSubst a π) _⟩, ?_⟩
  apply Subtype.ext
  rw [show ((∑ i ∈ Finset.range p, _ : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _ from map_sum (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _]
  conv_lhs => rw [eq_sum_comp_artinSchreierSubst_mul_fallingProduct (p := p) a π hπ x.2]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  show _ = ((_ : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ((_ : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  rw [coe_translationDifferenceOperator_b_boundedX a π hπ0 hπ hm']
  show _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (C (((m.factorial : ℕ) : P)) * limitCoeff (p := p) a π x m) * _
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul]
  have : C (((m.factorial : ℕ) : P)) * C (((m.factorial : ℕ) : P)⁻¹) = (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    rw [← map_mul, mul_inv_cancel₀ (natCast_factorial_ne_zero_of_lt hm'), map_one]
  calc Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (limitCoeff (p := p) a π x m) * fallingProduct a π m
      = C (((m.factorial : ℕ) : P)) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (limitCoeff (p := p) a π x m) *
          (fallingProduct a π m * C (((m.factorial : ℕ) : P)⁻¹)) := by
        rw [mul_comm (fallingProduct a π m), ← mul_assoc, mul_assoc _ _ (C _), mul_comm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ _) (C _⁻¹)]
        rw [← mul_assoc, this, one_mul]
    _ = _ := rfl

theorem comp_translation_eq_self_iff (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) F = F ↔ ∃ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G ∧ F = subst (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) G := by
  set S := translationDifferenceOperator (p := p) a π hπ0 hπ
  constructor
  · intro hinv
    have hD : S.D ⟨F, hF⟩ = 0 := by
      rw [translationDifferenceOperator_D_eq]
      have : translationHom a π hπ ⟨F, hF⟩ = ⟨F, hF⟩ := Subtype.ext (by rw [coe_translationHom]; exact hinv)
      rw [this, sub_self, mul_zero]
    exact S.mem_of_divDiff_eq_zero (differenceOperator_eq_zero_of_mem_boundedSubstRange a π hπ0 hπ) (translationDifferenceOperator_D_boundedX a π hπ0 hπ) (exists_eq_sum_boundedSubstRange_mul_b a π hπ0 hπ) _ hD
  · rintro ⟨G, hG, rfl⟩
    have h := differenceOperator_eq_zero_of_mem_boundedSubstRange a π hπ0 hπ ⟨_, ?_⟩ ⟨G, hG, rfl⟩
    · have hT := S.endo_eq_self_of_divDiff_eq_zero h
      have := congrArg Subtype.val hT
      exact this
    · exact hF

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
