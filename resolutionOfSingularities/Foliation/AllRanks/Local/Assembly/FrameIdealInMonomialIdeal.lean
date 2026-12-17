import Foliation.AllRanks.Local.Assembly.CentreLocalRingInChart

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing Desingularization.LogRegularModels Compat.Torification

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem mem_monomialIdeal_of_unitMon_pos (C : RationalChart D) (hC : C.IsChart) (hA : C.MonomialCondition) (a : D.A) (hMon : C.IsUnitMulMonomial (a : E))
    (hPos : ∃ c : Fin C.r → ℤ, (∀ i, 1 ≤ c i) ∧ D.residueValue a = ∑ i, (c i : ℝ) * C.valuationXPrime i) :
    ∃ g : C.R, (a : E) = (∏ i, C.xPrimeE i) * (g : E) := by
  obtain ⟨u, hu, b, hb⟩ := hMon
  obtain ⟨c, hc1, hc⟩ := hPos
  have hw := w_eq_sum_lat_of_unitMon C hC hA a u hu b hb
  have hbc := lat_combination_injective C hA (fun i => (b i : ℤ)) c (by simp only [Int.cast_natCast]; rw [← hc, hw])
  have hb1 : ∀ i, 1 ≤ b i := fun i => by
    have h1 : (b i : ℤ) = c i := congrFun hbc i
    have h2 := hc1 i
    omega
  refine ⟨u * ∏ i, C.monomialParam i ^ (b i - 1), ?_⟩
  rw [hb]
  simp only [RationalChart.monomial, RationalChart.xPrimeE]
  push_cast
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_succ', Nat.sub_add_cancel (hb1 i)]

theorem spanIn_mem_monomialIdeal (C : RationalChart D) (hC : C.IsChart) {W : Model k D.K} {AK : Subalgebra k D.K} {w : SeminormPoint k D.K}
    (hL : IsLinkedToModel D W AK w) {R₀ : Subalgebra k D.K} (hR₀ : R₀ ∈ spec AK) (hc : w.HasCenter R₀) (Sβ : Set D.K)
    (hgen : ∀ x ∈ Sβ, ∃ g : C.R, ((x : D.K) : E) = (∏ i, C.xPrimeE i) * (g : E)) :
    ∀ f ∈ spanIn R₀ Sβ, ∃ g : C.R, ((f : D.K) : E) = (∏ i, C.xPrimeE i) * (g : E) := by
  intro f hf
  refine Submodule.span_induction (p := fun f _ => ∃ g : C.R, ((f : D.K) : E) = (∏ i, C.xPrimeE i) * (g : E))
    (fun x hx => hgen x hx) ⟨0, by simp⟩ (fun x y _ _ ⟨g1, h1⟩ ⟨g2, h2⟩ => ⟨g1 + g2, by
      rw [IntermediateField.coe_add, h1, h2, Subalgebra.coe_add, mul_add]⟩) (fun r x _ ⟨g, h⟩ => ?_) hf
  refine ⟨⟨((r : D.K) : E), centreLocalRing_le_chart C hC hL hR₀ hc r r.2⟩ * g, ?_⟩
  show (((r : D.K) * x : D.K) : E) = _
  rw [IntermediateField.coe_mul, h, Subalgebra.coe_mul]; ring

def IsUnitTimesLaurentMonomial (C : RationalChart D) (z : E) : Prop := ∃ U : C.R, IsUnit U ∧ ∃ c : Fin C.r → ℤ, z = (U : E) * C.laurentMonomial c

theorem laurentMonomial_add (C : RationalChart D) (hx : ∀ i, C.xPrimeE i ≠ 0) (c c' : Fin C.r → ℤ) :
    C.laurentMonomial (c + c') = C.laurentMonomial c * C.laurentMonomial c' := by
  unfold RationalChart.laurentMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem laurentMonomial_neg (C : RationalChart D) (c : Fin C.r → ℤ) : C.laurentMonomial (-c) = (C.laurentMonomial c)⁻¹ := by
  unfold RationalChart.laurentMonomial
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_neg _ _

theorem isUnitTimesLaurentMonomial_mul (C : RationalChart D) (hx : ∀ i, C.xPrimeE i ≠ 0) {z z' : E} (h : IsUnitTimesLaurentMonomial C z) (h' : IsUnitTimesLaurentMonomial C z') :
    IsUnitTimesLaurentMonomial C (z * z') := by
  obtain ⟨U, hU, c, rfl⟩ := h
  obtain ⟨U', hU', c', rfl⟩ := h'
  exact ⟨U * U', hU.mul hU', c + c', by rw [laurentMonomial_add C hx, Subalgebra.coe_mul]; ring⟩

theorem isUnitTimesLaurentMonomial_inv (C : RationalChart D) {z : E} (h : IsUnitTimesLaurentMonomial C z) : IsUnitTimesLaurentMonomial C z⁻¹ := by
  obtain ⟨U, hU, c, rfl⟩ := h
  refine ⟨((hU.unit⁻¹ : C.Rˣ) : C.R), (hU.unit⁻¹).isUnit, -c, ?_⟩
  rw [laurentMonomial_neg, mul_inv]
  congr 1
  have : ((hU.unit⁻¹ : C.Rˣ) : C.R) * U = 1 := hU.unit.inv_mul
  have h2 : (((hU.unit⁻¹ : C.Rˣ) : C.R) : E) * (U : E) = 1 := by
    have h3 := congrArg (fun t : C.R => (t : E)) this
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h3
    exact h3
  exact (eq_inv_of_mul_eq_one_left h2).symm

theorem isUnitTimesLaurentMonomial_pow (C : RationalChart D) (hx : ∀ i, C.xPrimeE i ≠ 0) {z : E} (h : IsUnitTimesLaurentMonomial C z) (m : ℕ) : IsUnitTimesLaurentMonomial C (z ^ m) := by
  induction m with
  | zero => exact ⟨1, isUnit_one, 0, by simp [RationalChart.laurentMonomial]⟩
  | succ m ih => rw [pow_succ]; exact isUnitTimesLaurentMonomial_mul C hx ih h

theorem isUnitTimesLaurentMonomial_laurentMonomial (C : RationalChart D) (c : Fin C.r → ℤ) : IsUnitTimesLaurentMonomial C (C.laurentMonomial c) := ⟨1, isUnit_one, c, by simp⟩

theorem isUnitTimesLaurentMonomial_of_isUnitMulMonomial (C : RationalChart D) {z : E} (h : C.IsUnitMulMonomial z) : IsUnitTimesLaurentMonomial C z := by
  obtain ⟨U, hU, b, rfl⟩ := h
  refine ⟨U, hU, fun i => (b i : ℤ), ?_⟩
  simp [RationalChart.monomial, RationalChart.laurentMonomial]

theorem unitMonomialGenerator_at_normalisation [CharZero k] {n ρ : ℕ} (hV : D.IsValidWithoutGoodOrDensity n ρ) (C : RationalChart D) (hR : C.IsOfRationalType)
    (y₁ : Subalgebra k D.K) (hS : (Statement.mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K)
    (fπ : E) (hfK : fπ ∈ D.K) (xv yv : D.A) (hxv : xv ∈ D.monomials) (hyv : yv ∈ D.monomials) (a : Fin D.numBoundary → ℕ)
    (ha : ∀ i, 0 < a i) (hfv : fπ = (xv : E) / (yv : E) * ∏ i, D.n i ^ a i)
    (hβ : ∃ g : C.R, fπ = (∏ i, C.xPrimeE i) * (g : E)) :
    ∃ a' : Fin (C.r + D.numBoundary) → ℕ, (∀ i, 0 < a' i) ∧
      ∀ M : Ideal (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder), M.IsMaximal →
        ∃ v ∈ Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M,
          v⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M ∧ fπ = v * ∏ i, C.kummerRoots i ^ a' i := by
  obtain ⟨hC, hA, -, -, -⟩ := id hR
  obtain ⟨-, hmp, -, heps, -, -, -, hMon, -, hnsg⟩ := hA
  have hxpE0 : ∀ l, C.xPrimeE l ≠ 0 := fun l h0 => heps l (by
    have : C.monomialParam l = 0 := Subtype.ext h0
    rw [this, map_zero])
  have hn0 := boundaryRoot_ne_zero hV
  have hsg0 : ∀ i, C.sigmaE i ≠ 0 := fun i h0 => hn0 i (by rw [hnsg i]; simp [RationalChart.sigmaE] at h0 ⊢; simp [h0])
  have hone : IsUnitTimesLaurentMonomial C 1 := ⟨1, isUnit_one, 0, by simp [RationalChart.laurentMonomial]⟩
  have hQ3 : IsUnitTimesLaurentMonomial C (∏ i, C.laurentMonomial (C.boundaryExponent i) ^ a i) :=
    Finset.prod_induction _ (IsUnitTimesLaurentMonomial C) (fun _ _ h h' => isUnitTimesLaurentMonomial_mul C hxpE0 h h') hone
      (fun i _ => isUnitTimesLaurentMonomial_pow C hxpE0 (isUnitTimesLaurentMonomial_laurentMonomial C _) _)
  have hQ : IsUnitTimesLaurentMonomial C ((xv : E) / (yv : E) * ∏ i, C.laurentMonomial (C.boundaryExponent i) ^ a i) := by
    rw [div_eq_mul_inv]
    exact isUnitTimesLaurentMonomial_mul C hxpE0 (isUnitTimesLaurentMonomial_mul C hxpE0 (isUnitTimesLaurentMonomial_of_isUnitMulMonomial C (hMon xv hxv))
      (isUnitTimesLaurentMonomial_inv C (isUnitTimesLaurentMonomial_of_isUnitMulMonomial C (hMon yv hyv)))) hQ3
  obtain ⟨U, hU, c, hUc⟩ := hQ
  have hfE : fπ = (U : E) * C.laurentMonomial c * ∏ i, C.sigmaE i ^ a i := by
    rw [hfv, ← hUc]
    have : ∏ i, D.n i ^ a i = (∏ i, C.sigmaE i ^ a i) * ∏ i, C.laurentMonomial (C.boundaryExponent i) ^ a i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hnsg i, mul_pow]; rfl
    rw [this]; ring
  obtain ⟨g, hg⟩ := hβ
  have hc1 : ∀ j, 1 ≤ c j := fun j =>
    one_le_exponent_of_mem_monomialIdeal C hR hsg0 U hU c a g (by rw [← hfE, hg]) j
  let a' : Fin (C.r + D.numBoundary) → ℕ := Fin.append (fun j => (c j).toNat) a
  have ha' : ∀ i, 0 < a' i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun i => ?_) i
    · simp only [a', Fin.append_left]; have := hc1 j; omega
    · simp only [a', Fin.append_right]; exact ha i
  have hprod : ∏ i, C.kummerRoots i ^ a' i = C.laurentMonomial c * ∏ i, C.sigmaE i ^ a i := by
    rw [Fin.prod_univ_add]
    simp only [a', RationalChart.kummerRoots, Fin.append_left, Fin.append_right]
    congr 1
    unfold RationalChart.laurentMonomial
    refine Finset.prod_congr rfl fun j _ => ?_
    have : c j = ((c j).toNat : ℤ) := by have := hc1 j; omega
    rw [this, zpow_natCast, Int.toNat_natCast]
  have hP0 : ∏ i, C.kummerRoots i ^ a' i ≠ 0 := by
    rw [hprod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hxpE0 j))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hsg0 i))
  have hf' : fπ = (U : E) * ∏ i, C.kummerRoots i ^ a' i := by rw [hprod, hfE]; ring
  have hG1n : ∀ i, C.kummerRadicands i = C.kummerRoots i ^ C.chartRootOrder := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [RationalChart.kummerRadicands, RationalChart.kummerRoots]
    · simp [RationalChart.kummerRadicands, RationalChart.kummerRoots]
  have hPK : (∏ i, C.kummerRoots i ^ a' i) ^ C.chartRootOrder ∈ D.K := by
    rw [← Finset.prod_pow]
    refine prod_mem fun i _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, ← hG1n]
    exact pow_mem (chartRootPowers_mem_K hV hR i) _
  have hKp : ∀ z ∈ D.K, z ∈ kummerExtension D.K C.kummerRoots C.chartRootOrder := fun z hz => by
    show z ∈ (IntermediateField.adjoin D.K (Set.range C.kummerRoots ∪ {z : E | z ^ C.chartRootOrder = 1})).restrictScalars k
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : D.K)
  have hn1Kp : ∀ i, C.kummerRoots i ∈ kummerExtension D.K C.kummerRoots C.chartRootOrder := fun i => by
    show C.kummerRoots i ∈ (IntermediateField.adjoin D.K (Set.range C.kummerRoots ∪ {z : E | z ^ C.chartRootOrder = 1})).restrictScalars k
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  have hPKp : ∏ i, C.kummerRoots i ^ a' i ∈ kummerExtension D.K C.kummerRoots C.chartRootOrder := prod_mem fun i _ => pow_mem (hn1Kp i) _
  have hUeq : (U : E) = fπ / ∏ i, C.kummerRoots i ^ a' i := by rw [hf', mul_div_cancel_right₀ _ hP0]
  have hOnor : ∀ z : E, z ∈ C.R → z ^ C.chartRootOrder ∈ D.K → z ∈ kummerExtension D.K C.kummerRoots C.chartRootOrder →
      z ∈ kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder := by
    intro z hzR hzK hzKp
    have hzS : z ^ C.chartRootOrder ∈ (Statement.mapToExtension D.K y₁ : Set E) := by
      rw [hS]
      refine ⟨⟨C.R.pow_mem hzR _, ?_⟩, hzK⟩
      show z ^ C.chartRootOrder ∈ C.chartGaloisExtension
      exact C.chartGaloisExtension.algebraMap_mem (⟨z ^ C.chartRootOrder, hzK⟩ : D.K)
    refine ⟨?_, hzKp⟩
    show IsIntegral (Statement.mapToExtension D.K y₁) z
    refine ⟨Polynomial.X ^ C.chartRootOrder - Polynomial.C ⟨z ^ C.chartRootOrder, hzS⟩, Polynomial.monic_X_pow_sub_C _ hmp.ne', ?_⟩
    simp [Polynomial.eval₂_sub]
  have hUO : (U : E) ∈ kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder := by
    refine hOnor _ U.2 ?_ ?_
    · rw [hUeq, div_pow]; exact D.K.div_mem (pow_mem hfK _) hPK
    · rw [hUeq]; exact (kummerExtension D.K C.kummerRoots C.chartRootOrder).div_mem (hKp _ hfK) hPKp
  have hUinvR : (U : E)⁻¹ ∈ C.R := by
    have : ((hU.unit⁻¹ : C.Rˣ) : C.R) * U = 1 := hU.unit.inv_mul
    have h3 := congrArg (fun t : C.R => (t : E)) this
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h3
    rw [← eq_inv_of_mul_eq_one_left h3]; exact Subtype.property _
  have hUO' : (U : E)⁻¹ ∈ kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder := by
    refine hOnor _ hUinvR ?_ ?_
    · rw [inv_pow, hUeq, div_pow]; exact D.K.inv_mem (D.K.div_mem (pow_mem hfK _) hPK)
    · rw [hUeq]; exact (kummerExtension D.K C.kummerRoots C.chartRootOrder).inv_mem ((kummerExtension D.K C.kummerRoots C.chartRootOrder).div_mem (hKp _ hfK) hPKp)
  refine ⟨a', ha', fun M hM => ⟨(U : E), ?_, ?_, hf'⟩⟩
  · exact Slicing.mem_localizationAt_of_mem _ hM.isPrime ⟨_, hUO⟩
  · exact Slicing.mem_localizationAt_of_mem _ hM.isPrime ⟨_, hUO'⟩

end Foliation.AllRanks.Local.Assembly
