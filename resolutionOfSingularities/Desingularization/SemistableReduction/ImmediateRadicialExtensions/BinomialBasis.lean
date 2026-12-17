import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DifferenceOperatorSolutions
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma coe_binomialBasis_eq_prod (S : Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData (BoundedSeries j P) p) (h : BoundedSeries j P) (hπS : ((S.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (constantCoeff (τ a₀)))
    {m : ℕ} (hm : m < p) :
    ((S.fallingBinomial h m : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (∏ k ∈ Finset.range m, ((h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C ((k : P) * constantCoeff (τ a₀)))) *
      C (((m.factorial : ℕ) : P)⁻¹) := by
  have hne : ((m.factorial : ℕ) : P) ≠ 0 := (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) hm).ne_zero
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
  rw [show (((∏ k ∈ Finset.range m, (h - (k : BoundedSeries j P) * S.π)) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      ∏ k ∈ Finset.range m, (((h - (k : BoundedSeries j P) * S.π) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from
        map_prod (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  show (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((k : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ((S.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [hπS, show ((k : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (k : P) from by rw [map_natCast]; rfl, ← map_mul]

lemma IsSmallPeriodicSubstitution.coe_uniformizer_eq_C (H : IsSmallPeriodicSubstitution p τ a₀) : ((H.differenceOperator.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (constantCoeff (τ a₀)) := by
  show ((algebraMap P (BoundedSeries j P) (constantCoeff (τ a₀)) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]

lemma IsSmallPeriodicSubstitution.isIntegral_b (H : IsSmallPeriodicSubstitution p τ a₀) {h : BoundedSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) {m : ℕ} (hm : m < p) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((H.differenceOperator.fallingBinomial h m : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [coe_binomialBasis_eq_prod H.differenceOperator h H.coe_uniformizer_eq_C hm]
  refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul ?_ (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C ?_)
  · refine Finset.prod_induction _ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (fun x y hx hy => Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hx hy) Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_one (fun k _ => ?_)
    rw [sub_eq_add_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hh (fun I => ?_)
    rw [map_neg, norm_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C ?_ I
    rw [norm_mul]
    exact mul_le_one₀ (norm_natCast_le_one k) (norm_nonneg _) H.lt.le
  · rw [norm_inv, Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates.norm_natCast_eq_one (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) hm).ne_zero, inv_one]

lemma IsSmallPeriodicSubstitution.isIntegral_iterate_differenceOperator_D (H : IsSmallPeriodicSubstitution p τ a₀) (k : ℕ) (f : BoundedSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((H.differenceOperator.D^[k] f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (fun J => (H.norm_coeff_differenceOperator_D_le f J).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf))

lemma IsSmallPeriodicSubstitution.isInt_components_of_eq_sum (H : IsSmallPeriodicSubstitution p τ a₀) {h : BoundedSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hDh : H.differenceOperator.D h = 1)
    (x : BoundedSeries j P) (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (z : ℕ → BoundedSeries j P) (hz : ∀ i, H.differenceOperator.D (z i) = 0)
    (hs : x = ∑ i ∈ Finset.range p, z i * H.differenceOperator.fallingBinomial h i) : ∀ m < p, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have Q : ∀ n, ∀ m, p - n ≤ m → m < p → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro n
    induction n with
    | zero => intro m h1 h2; omega
    | succ n ih =>
      intro m h1 h2
      by_cases hmn : p - n ≤ m
      · exact ih m hmn h2
      have e1 : H.differenceOperator.D^[m] x = ∑ i ∈ Finset.range p,
          ((if m < i then z i * H.differenceOperator.fallingBinomial h (i - m) else 0) + (if i = m then z m else 0)) := by
        rw [hs, H.differenceOperator.iterate_divDiff_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [H.differenceOperator.iterate_divDiff_mul_fallingBinomial hDh (hz i) m (Finset.mem_range.1 hi)]
        by_cases hlt : m < i
        · rw [if_pos hlt.le, if_pos hlt, if_neg (by omega), add_zero]
        · by_cases heq : i = m
          · subst heq; rw [if_pos le_rfl, if_neg (lt_irrefl _), if_pos rfl, zero_add, Nat.sub_self,
              H.differenceOperator.fallingBinomial_zero, mul_one]
          · rw [if_neg (by omega), if_neg hlt, if_neg heq, add_zero]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range p) m (fun _ => z m),
        if_pos (Finset.mem_range.2 h2)] at e1
      have e2 : z m = H.differenceOperator.D^[m] x - ∑ i ∈ Finset.range p, (if m < i then z i * H.differenceOperator.fallingBinomial h (i - m) else 0) := by
        rw [e1]; ring
      rw [e2]
      show Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (((H.differenceOperator.D^[m] x : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) -
        ((∑ i ∈ Finset.range p, (if m < i then z i * H.differenceOperator.fallingBinomial h (i - m) else 0) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      rw [sub_eq_add_neg]
      refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (H.isIntegral_iterate_differenceOperator_D m x hx) (fun I => ?_)
      rw [map_neg, norm_neg]
      rw [show ((∑ i ∈ Finset.range p, (if m < i then z i * H.differenceOperator.fallingBinomial h (i - m) else 0) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
        ∑ i ∈ Finset.range p, (((if m < i then z i * H.differenceOperator.fallingBinomial h (i - m) else 0) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from
          map_sum (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _]
      refine norm_coeff_sum_le _ _ zero_le_one (fun i hi K => ?_) I
      split_ifs with hmi
      · exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul (ih i (by omega) (Finset.mem_range.1 hi)) (H.isIntegral_b hh (by
          have := Finset.mem_range.1 hi; omega)) K
      · simp
  intro m hm
  exact Q p m (by omega) hm

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsSmallPeriodicSubstitution.b_eq_prod (H : IsSmallPeriodicSubstitution p τ a₀) (h : BoundedSeries j P) {i : ℕ} (hi : 1 ≤ i) (hip : i < p) :
    ((H.differenceOperator.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      (∏ k ∈ Finset.range (i - 1), ((h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C (((k + 1 : ℕ) : P) * constantCoeff (τ a₀)))) *
        (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * C (((i.factorial : ℕ) : P)⁻¹) := by
  rw [coe_binomialBasis_eq_prod H.differenceOperator h H.coe_uniformizer_eq_C hip]
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  rw [Finset.prod_range_succ', Nat.add_sub_cancel]
  simp

lemma IsSmallPeriodicSubstitution.constantCoeff_b_eq_zero_and_coeff_single_le (H : IsSmallPeriodicSubstitution p τ a₀) {h : BoundedSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (h0 : constantCoeff (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) {i : ℕ} (hi : 1 ≤ i) (hip : i < p) (c : Fin j) :
    constantCoeff ((H.differenceOperator.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 ∧
    (i = 1 → ((H.differenceOperator.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = h) ∧
    (2 ≤ i → ‖coeff (Finsupp.single c 1) ((H.differenceOperator.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖constantCoeff (τ a₀)‖) := by
  rw [H.b_eq_prod h hi hip]
  refine ⟨by simp [h0], fun h1 => by subst h1; simp, fun h2 => ?_⟩
  set R := ∏ k ∈ Finset.range (i - 1), ((h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C (((k + 1 : ℕ) : P) * constantCoeff (τ a₀)))
  rw [show R * (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * C (((i.factorial : ℕ) : P)⁻¹) =
      C (((i.factorial : ℕ) : P)⁻¹) * (R * (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) by ring, coeff_C_mul, coeff_single_mul, h0, mul_zero,
    zero_add, norm_mul, norm_mul, norm_inv,
    Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates.norm_natCast_eq_one (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) hip).ne_zero, inv_one, one_mul]
  have hR : ‖constantCoeff R‖ ≤ ‖constantCoeff (τ a₀)‖ := by
    simp only [R, map_prod, map_sub, h0, constantCoeff_C, zero_sub, norm_prod, norm_neg]
    have hle : ∀ k ∈ Finset.range (i - 1), ‖((k + 1 : ℕ) : P) * constantCoeff (τ a₀)‖ ≤
        ‖constantCoeff (τ a₀)‖ := fun k _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _)
    calc ∏ k ∈ Finset.range (i - 1), ‖((k + 1 : ℕ) : P) * constantCoeff (τ a₀)‖
        ≤ ∏ _k ∈ Finset.range (i - 1), ‖constantCoeff (τ a₀)‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hle
      _ = ‖constantCoeff (τ a₀)‖ ^ (i - 1) := by simp
      _ ≤ ‖constantCoeff (τ a₀)‖ := pow_le_of_le_one (norm_nonneg _) H.lt.le (by omega)
  exact (mul_le_of_le_one_right (norm_nonneg _) (hh _)).trans hR

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsSmallPeriodicSubstitution.norm_linearCoeff_decomp_zero_sub_le (H : IsSmallPeriodicSubstitution p τ a₀) {h : BoundedSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (h0 : constantCoeff (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0)
    (hlin : ∀ c, ‖coeff (Finsupp.single c 1) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if c = a₀ then 1 else 0)‖ ≤
      ‖constantCoeff (τ a₀)‖)
    (x : BoundedSeries j P) (z : ℕ → BoundedSeries j P) (hzi : ∀ m < p, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hs : x = ∑ i ∈ Finset.range p, z i * H.differenceOperator.fallingBinomial h i) (c : Fin j) :
    ‖coeff (Finsupp.single c 1) (z 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (coeff (Finsupp.single c 1) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) -
      constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0))‖ ≤ ‖constantCoeff (τ a₀)‖ := by
  have hp2 := hp.out.two_le
  set e := Finsupp.single c 1
  let t : ℕ → P := fun i => coeff e (((z i * H.differenceOperator.fallingBinomial h i : BoundedSeries j P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  have hx : coeff e (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ i ∈ Finset.range p, t i := by
    rw [hs, show ((∑ i ∈ Finset.range p, z i * H.differenceOperator.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      ∑ i ∈ Finset.range p, ((z i * H.differenceOperator.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from map_sum (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _,
      map_sum]
  have ht0 : t 0 = coeff e (z 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    simp only [t, H.differenceOperator.fallingBinomial_zero, mul_one]
  have hti : ∀ i, 1 ≤ i → i < p → t i = constantCoeff (z i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) *
      coeff e ((H.differenceOperator.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun i hi hip => by
    simp only [t, Subalgebra.coe_mul, e]
    rw [coeff_single_mul, (H.constantCoeff_b_eq_zero_and_coeff_single_le hh h0 hi hip c).1, mul_zero, zero_add]
  let s : ℕ → P := fun i => (if i = 0 then 0 else -t i) +
    (if i = 1 then constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0) else 0)
  have hsum : coeff e (z 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (coeff e (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) -
      constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0)) = ∑ i ∈ Finset.range p, s i := by
    simp only [s, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range p) 1,
      if_pos (Finset.mem_range.2 (show 1 < p by omega))]
    have : ∑ i ∈ Finset.range p, (if i = 0 then (0 : P) else -t i) = -(∑ i ∈ Finset.range p, t i) + t 0 := by
      rw [← Finset.sum_neg_distrib]
      have hpt : ∀ i ∈ Finset.range p, (if i = 0 then (0 : P) else -t i) = -t i + (if i = 0 then t 0 else 0) :=
        fun i _ => by split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range p) 0,
        if_pos (Finset.mem_range.2 (by omega))]
    rw [this, hx, ht0]; ring
  rw [hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i hi => ?_)
  have hip := Finset.mem_range.1 hi
  simp only [s]
  by_cases h0i : i = 0
  · subst h0i; simp
  by_cases h1i : i = 1
  · subst h1i
    rw [if_neg (by omega), if_pos rfl, hti 1 le_rfl (by omega), (H.constantCoeff_b_eq_zero_and_coeff_single_le hh h0 le_rfl (by omega) c).2.1 rfl]
    rw [show -(constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * coeff e (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
      constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0) =
      -(constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (coeff e (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if c = a₀ then 1 else 0))) by ring,
      norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (hzi 1 (by omega)))).trans
      (hlin c)
  · rw [if_neg h0i, if_neg h1i, add_zero, norm_neg, hti i (by omega) hip, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (hzi i hip))).trans
      ((H.constantCoeff_b_eq_zero_and_coeff_single_le hh h0 (by omega) hip c).2.2 (by omega))

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
