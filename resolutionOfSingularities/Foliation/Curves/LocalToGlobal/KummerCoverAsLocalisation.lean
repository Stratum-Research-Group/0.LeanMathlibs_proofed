import Foliation.Curves.LocalToGlobal.KummerCoverNormality

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def fractionsWithUnitDenominators (St H : Subalgebra k E) : Set E :=
  {z | ∃ a ∈ H, ∃ b ∈ H, b ≠ 0 ∧ ¬ Statement.CompleteModels.IsNonunitIn (St : Set E) b ∧ z = a / b}

theorem not_isNonunitIn_iff (St : Subalgebra k E) {b : E} :
    ¬ Statement.CompleteModels.IsNonunitIn (St : Set E) b ↔ b ≠ 0 ∧ b⁻¹ ∈ St := by
  unfold Statement.CompleteModels.IsNonunitIn
  push Not
  exact Iff.rfl

def fractionsWithUnitDenominatorsSubalgebra (St H : Subalgebra k E) (hH : H ≤ St) : Subalgebra k E where
  carrier := fractionsWithUnitDenominators St H
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, hbu, rfl⟩ ⟨a', ha', b', hb', hb0', hbu', rfl⟩
    refine ⟨a * a', H.mul_mem ha ha', b * b', H.mul_mem hb hb', mul_ne_zero hb0 hb0', ?_, by rw [div_mul_div_comm]⟩
    rw [not_isNonunitIn_iff] at *
    exact ⟨mul_ne_zero hb0 hb0', by rw [mul_inv]; exact St.mul_mem hbu.2 hbu'.2⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, hbu, rfl⟩ ⟨a', ha', b', hb', hb0', hbu', rfl⟩
    refine ⟨a * b' + a' * b, H.add_mem (H.mul_mem ha hb') (H.mul_mem ha' hb), b * b', H.mul_mem hb hb',
      mul_ne_zero hb0 hb0', ?_, by field_simp⟩
    rw [not_isNonunitIn_iff] at *
    exact ⟨mul_ne_zero hb0 hb0', by rw [mul_inv]; exact St.mul_mem hbu.2 hbu'.2⟩
  algebraMap_mem' r := ⟨algebraMap k E r, H.algebraMap_mem r, 1, H.one_mem, one_ne_zero,
    (not_isNonunitIn_iff St).2 ⟨one_ne_zero, by rw [inv_one]; exact St.one_mem⟩, (div_one _).symm⟩

theorem mem_fractionsWithUnitDenominators_of_mem (St H : Subalgebra k E) {z : E} (hz : z ∈ H) : z ∈ fractionsWithUnitDenominators St H :=
  ⟨z, hz, 1, H.one_mem, one_ne_zero, (not_isNonunitIn_iff St).2 ⟨one_ne_zero, by rw [inv_one]; exact St.one_mem⟩,
    (div_one _).symm⟩

theorem fractionsWithUnitDenominators_subset (St H : Subalgebra k E) (hH : H ≤ St) {z : E} (hz : z ∈ fractionsWithUnitDenominators St H) : z ∈ St := by
  obtain ⟨a, ha, b, hb, -, hbu, rfl⟩ := hz
  rw [not_isNonunitIn_iff] at hbu
  rw [div_eq_mul_inv]; exact St.mul_mem (hH ha) hbu.2

theorem div_mem_fractionsWithUnitDenominators (St H : Subalgebra k E) (hH : H ≤ St) {a b : E} (ha : a ∈ fractionsWithUnitDenominators St H) (hb : b ∈ fractionsWithUnitDenominators St H)
    (hbu : ¬ Statement.CompleteModels.IsNonunitIn (St : Set E) b) : a / b ∈ fractionsWithUnitDenominators St H := by
  obtain ⟨a1, ha1, a2, ha2, ha20, ha2u, rfl⟩ := ha
  obtain ⟨b1, hb1, b2, hb2, hb20, hb2u, rfl⟩ := hb
  rw [not_isNonunitIn_iff] at ha2u hb2u hbu
  have hb10 : b1 ≠ 0 := by intro h; apply hbu.1; rw [h, zero_div]
  refine ⟨a1 * b2, H.mul_mem ha1 hb2, a2 * b1, H.mul_mem ha2 hb1, mul_ne_zero ha20 hb10, ?_, by field_simp⟩
  rw [not_isNonunitIn_iff]
  refine ⟨mul_ne_zero ha20 hb10, ?_⟩
  have e : (a2 * b1)⁻¹ = a2⁻¹ * ((b1 / b2)⁻¹ * b2⁻¹) := by field_simp
  rw [e]
  exact St.mul_mem ha2u.2 (St.mul_mem hbu.2 hb2u.2)

section

variable {S : StrictHenselianSetting k Ω E}

theorem up_mem_adjoin_up_frameParams (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {z : Ω} (hz : z ∈ Algebra.adjoin k (Set.range S.frame.residueCoord)) :
    S.residueEvalInv z ∈ Algebra.adjoin k (Set.range fun j => S.residueEvalInv (S.frame.residueCoord j)) := by
  have hKa : ∀ {w : Ω}, w ∈ Algebra.adjoin k (Set.range S.frame.residueCoord) → w ∈ algClosureInCompletion S.residueField := fun hw =>
    Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField ((Algebra.adjoin_le (s := Set.range S.frame.residueCoord) (S := S.residueField.toSubalgebra)
      (by rintro _ ⟨j, rfl⟩; exact hS.frame_standard.2.residueCoord_mem j)) hw)
  induction hz using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r => rw [up_algebraMap' h1 hS]; exact Subalgebra.algebraMap_mem _ r
  | add x y hx hy ihx ihy => rw [LiftAlgebra.up_add h1 hS (hKa hx) (hKa hy)]; exact Subalgebra.add_mem _ ihx ihy
  | mul x y hx hy ihx ihy => rw [LiftAlgebra.up_mul h1 hS (hKa hx) (hKa hy)]; exact Subalgebra.mul_mem _ ihx ihy

theorem norm_eq_one_of_mem_adjoin_frameParams (hS : S.IsStandard) {z : Ω} (hz : z ∈ Algebra.adjoin k (Set.range S.frame.residueCoord)) (hz0 : z ≠ 0) :
    ‖z‖ = 1 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hz
  obtain ⟨P, rfl⟩ := hz
  have hP : P ≠ 0 := by rintro rfl; exact hz0 (map_zero _)
  exact hS.frame_standard.2.residueCoord_algIndep P hP

theorem isUnit_in_Stil_of_not_mem_Pw (hS : S.IsStandard) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {b : E} (hb : b ∈ S.chartInterKummer c M)
    (hbP : b ∉ S.positiveValuationSet) : ¬ Statement.CompleteModels.IsNonunitIn (S.chartInterKummer c M : Set E) b := by
  obtain ⟨hb0, hbi⟩ := inverse_mem_henselRing_of_norm_ev_eq_one hS hL2 hD5 hc hM (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hb).1 hbP
  exact (not_isNonunitIn_iff _).2 ⟨hb0, mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hbi, inv_mem (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hb).2⟩⟩

theorem not_mem_Pw_of_isUnit_in_Stil (hS : S.IsStandard) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {b : E} (hb : b ∈ S.chartInterKummer c M)
    (hbu : ¬ Statement.CompleteModels.IsNonunitIn (S.chartInterKummer c M : Set E) b) : b ∉ S.positiveValuationSet := by
  rw [not_isNonunitIn_iff] at hbu
  obtain ⟨hb0, hbi⟩ := hbu
  have hOsh := henselRing_le_Osh hS hL2 hD5 hc hM
  intro hP
  have h1' : ‖S.residueEval b⁻¹‖ ≤ 1 := norm_ev_le_one_of_mem_henselRing hS hL2 hD5 hc hM (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hbi).1
  have he := hS.residueEval_mul _ (hOsh (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hb).1) _ (hOsh (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hbi).1)
  rw [mul_inv_cancel₀ hb0, ev_one_of_isStandard hS] at he
  have : (1 : ℝ) ≤ ‖S.residueEval b‖ * ‖S.residueEval b⁻¹‖ := by rw [← norm_mul, ← he, norm_one]
  have hP' : ‖S.residueEval b‖ < 1 := hP
  nlinarith [norm_nonneg (S.residueEval b), norm_nonneg (S.residueEval b⁻¹)]

theorem stil_eq_localisation_of_integralClosure (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice)
    (h2a : (S.chartInterKummer c M : Set E) =
      localizationAt (Algebra.adjoin k {h | h ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c M) h}) S.positiveValuationSet)
    (Co : Finset E) (hCo : (Co : Set E) = S.chartCoords c M) :
    (S.chartInterKummer c M : Set E) = {z | ∃ a ∈ integralOverCoordLocalization (S.chartInterKummer c M) (S.kummerExtension c) Co, ∃ b ∈ integralOverCoordLocalization (S.chartInterKummer c M) (S.kummerExtension c) Co,
      b ≠ 0 ∧ ¬ Statement.CompleteModels.IsNonunitIn (S.chartInterKummer c M : Set E) b ∧ z = a / b} := by
  classical
  have hMl : ∀ i, M i ∈ c.lattice := fun i => (hM i).2
  set St := S.chartInterKummer c M
  set H0 := Algebra.adjoin k (Co : Set E)
  have hH0 : H0 ≤ St := Algebra.adjoin_le (fun x hx => mem_Stil_of_mem_Co hS h1 h7 hc hMl (hCo ▸ hx))

  have hA : ∀ z, z ∈ S.chartPolynomialLocalization c M ↔ z ∈ fractionsWithUnitDenominators St H0 := by
    intro z; constructor
    · intro hz
      refine (Algebra.adjoin_le (S := fractionsWithUnitDenominatorsSubalgebra St H0 hH0) ?_) hz
      rintro w ⟨a, ha, b, hb, hbP, rfl⟩
      have hH : Algebra.adjoin k (S.residueEvalInv '' (IntermediateField.adjoin k (Set.range S.frame.residueCoord) : Set Ω) ∪ S.chartCoords c M) ≤
          fractionsWithUnitDenominatorsSubalgebra St H0 hH0 := by
        refine Algebra.adjoin_le ?_
        rintro x (⟨q, hq, rfl⟩ | hx)
        · have hq' : q ∈ IntermediateField.adjoin k ((Algebra.adjoin k (Set.range S.frame.residueCoord) : Subalgebra k Ω) : Set Ω) :=
            IntermediateField.adjoin.mono k _ _ Algebra.subset_adjoin hq
          obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_of_mem_adjoin_subalgebra _ hq'
          have hKa : ∀ {w : Ω}, w ∈ Algebra.adjoin k (Set.range S.frame.residueCoord) → w ∈ algClosureInCompletion S.residueField := fun hw =>
            Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField ((Algebra.adjoin_le (s := Set.range S.frame.residueCoord) (S := S.residueField.toSubalgebra)
              (by rintro _ ⟨j, rfl⟩; exact hS.frame_standard.2.residueCoord_mem j)) hw)
          have hlt : Algebra.adjoin k (Set.range fun j => S.residueEvalInv (S.frame.residueCoord j)) ≤ H0 :=
            Algebra.adjoin_mono (by rw [hCo]; intro y hy; exact Or.inl (Or.inl (Or.inl hy)))
          have hupa := hlt (up_mem_adjoin_up_frameParams hS h1 ha)
          have hupb := hlt (up_mem_adjoin_up_frameParams hS h1 hb)
          have hbK : S.residueEvalInv b ∈ S.functionField := by
            refine (Algebra.adjoin_le (S := S.functionField.toSubalgebra) ?_) (up_mem_adjoin_up_frameParams hS h1 hb)
            rintro _ ⟨j, rfl⟩; exact up_frameParam_mem_baseField hS h1 j
          have hnb : ‖S.residueEval (S.residueEvalInv b)‖ = 1 := by
            rw [(up_mem_liftFieldAlgClosure_and_ev_up h1 (hKa hb)).2]; exact norm_eq_one_of_mem_adjoin_frameParams hS hb hb0
          have hbu : ¬ Statement.CompleteModels.IsNonunitIn (St : Set E) (S.residueEvalInv b) :=
            isUnit_in_Stil_of_not_mem_Pw hS hL2 hD5 hc hM (hH0 hupb) (by intro h; have : ‖S.residueEval (S.residueEvalInv b)‖ < 1 := h; linarith)
          show S.residueEvalInv (a / b) ∈ fractionsWithUnitDenominators St H0
          rw [div_eq_mul_inv, LiftAlgebra.up_mul h1 hS (hKa ha) (inv_mem (hKa hb)), LiftAlgebra.up_inv h1 hS (hKa hb), ← div_eq_mul_inv]
          exact ⟨S.residueEvalInv a, hupa, S.residueEvalInv b, hupb, ((not_isNonunitIn_iff _).1 hbu).1, hbu, rfl⟩
        · exact mem_fractionsWithUnitDenominators_of_mem St H0 (Algebra.subset_adjoin (by rw [hCo]; exact hx))
      have haF := hH ha
      have hbF := hH hb
      exact div_mem_fractionsWithUnitDenominators St H0 hH0 haF hbF (isUnit_in_Stil_of_not_mem_Pw hS hL2 hD5 hc hM (fractionsWithUnitDenominators_subset St H0 hH0 hbF) hbP)
    · rintro ⟨a, ha, b, hb, -, hbu, rfl⟩
      have hsub : H0 ≤ Algebra.adjoin k (S.residueEvalInv '' (IntermediateField.adjoin k (Set.range S.frame.residueCoord) : Set Ω) ∪ S.chartCoords c M) :=
        Algebra.adjoin_mono (by rw [hCo]; exact Set.subset_union_right)
      exact Algebra.subset_adjoin ⟨a, hsub ha, b, hsub hb, not_mem_Pw_of_isUnit_in_Stil hS hL2 hD5 hc hM (hH0 hb) hbu, rfl⟩

  have hB : ∀ x, x ∈ integralOverCoordLocalization St (S.kummerExtension c) Co ↔ x ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c M) x := by
    intro x; constructor
    · rintro ⟨hxK, p, hp, hcoef, hpx⟩
      refine ⟨hxK, ?_⟩
      have hl : p ∈ Polynomial.lifts (algebraMap (S.chartPolynomialLocalization c M) E) := by
        rw [Polynomial.lifts_iff_coeff_lifts]
        intro j
        exact ⟨⟨_, (hA _).2 (hcoef j)⟩, rfl⟩
      obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
      refine ⟨q, hqm, ?_⟩
      rw [← Polynomial.eval_map, hq]; exact hpx
    · rintro ⟨hxK, q, hqm, hqx⟩
      refine ⟨hxK, q.map (algebraMap (S.chartPolynomialLocalization c M) E), hqm.map _, fun j => ?_, ?_⟩
      · rw [Polynomial.coeff_map]; exact (hA _).1 (q.coeff j).2
      · rw [Polynomial.eval_map]; exact hqx

  let ICs : Subalgebra k E :=
    (integralClosure (S.chartPolynomialLocalization c M) E).restrictScalars k ⊓ ((S.kummerExtension c).restrictScalars k).toSubalgebra
  have hICs : ∀ x, x ∈ ICs ↔ x ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c M) x := fun x =>
    ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hICS : ICs ≤ St := by
    intro x hx
    have : x ∈ (St : Set E) := by
      rw [h2a]
      exact Algebra.subset_adjoin ⟨x, Algebra.subset_adjoin ((hICs x).1 hx), 1, Subalgebra.one_mem _,
        one_not_mem_Pw hS, (div_one x).symm⟩
    exact this
  ext z
  constructor
  · intro hz
    have hz' : z ∈ (localizationAt (Algebra.adjoin k {h | h ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c M) h}) S.positiveValuationSet : Set E) := by
      rw [← h2a]; exact hz
    have hle : localizationAt (Algebra.adjoin k {h | h ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c M) h}) S.positiveValuationSet ≤
        fractionsWithUnitDenominatorsSubalgebra St ICs hICS := by
      refine Algebra.adjoin_le ?_
      rintro w ⟨a, ha, b, hb, hbP, rfl⟩
      have had : Algebra.adjoin k {h | h ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c M) h} ≤ ICs :=
        Algebra.adjoin_le (fun x hx => (hICs x).2 hx)
      have hbu := isUnit_in_Stil_of_not_mem_Pw hS hL2 hD5 hc hM (hICS (had hb)) hbP
      exact ⟨a, had ha, b, had hb, ((not_isNonunitIn_iff _).1 hbu).1, hbu, rfl⟩
    obtain ⟨a, ha, b, hb, hb0, hbu, rfl⟩ := hle hz'
    exact ⟨a, (hB a).2 ((hICs a).1 ha), b, (hB b).2 ((hICs b).1 hb), hb0, hbu, rfl⟩
  · rintro ⟨a, ha, b, hb, hb0, hbu, rfl⟩
    exact fractionsWithUnitDenominators_subset St ICs hICS ⟨a, (hICs a).2 ((hB a).1 ha), b, (hICs b).2 ((hB b).1 hb), hb0, hbu, rfl⟩

end

end Foliation.Curves.LocalToGlobal
