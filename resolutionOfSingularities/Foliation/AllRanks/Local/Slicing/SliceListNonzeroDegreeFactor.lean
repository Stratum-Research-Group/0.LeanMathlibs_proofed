import Foliation.AllRanks.Local.Slicing.SliceListParameters
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts

section Gen

variable {k EH : Type u} [Field k] [Field EH] [Algebra k EH]

def fractionFieldIn (S : Subalgebra k EH) : IntermediateField k EH where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, S.mul_mem ha hc, b * d, S.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), b * d, S.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' := fun c => ⟨algebraMap k EH c, S.algebraMap_mem c, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by rw [ha0]; simp⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem mem_fractionFieldIn_of_mem {S : Subalgebra k EH} {x : EH} (hx : x ∈ S) : x ∈ fractionFieldIn S :=
  ⟨x, hx, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩

theorem mem_of_isIntegral_of_mem_fractionFieldIn (S : Subalgebra k EH) [IsIntegrallyClosed S] {x : EH}
    (hx : x ∈ fractionFieldIn S) (hint : IsIntegral S x) : x ∈ S := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  have hinj : Function.Injective (Algebra.ofId S EH) := fun x y h => Subtype.ext h
  let φ : FractionRing S →ₐ[S] EH := IsFractionRing.liftAlgHom hinj
  set x' : FractionRing S := algebraMap S (FractionRing S) ⟨a, ha⟩ / algebraMap S (FractionRing S) ⟨b, hb⟩
  have hφ : φ x' = a / b := by
    simp only [x', map_div₀, AlgHom.commutes]; rfl
  rw [← hφ] at hint
  have hint' : IsIntegral S x' := (isIntegral_algHom_iff φ φ.toRingHom.injective).mp hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  rw [← hφ, ← hy, AlgHom.commutes]
  exact y.2

theorem isIntegral_subalgebra_of_mem (S : Subalgebra k EH) {z : EH} (hz : z ∈ S) : IsIntegral S z := by
  have : z = algebraMap S EH ⟨z, hz⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem adjoin_le_fractionFieldIn {T S : Subalgebra k EH} (hTS : T ≤ S) :
    IntermediateField.adjoin k (T : Set EH) ≤ fractionFieldIn S :=
  IntermediateField.adjoin_le_iff.mpr (fun _ hz => mem_fractionFieldIn_of_mem (hTS hz))

end Gen

section UnitMon

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

theorem chartMonomial_add (b b' : Fin C.r → ℕ) : C.monomial (b + b') = C.monomial b * C.monomial b' := by
  unfold RationalChart.monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Pi.add_apply, pow_add]

theorem chartMonomial_zero : C.monomial 0 = 1 := by
  unfold RationalChart.monomial; simp

theorem isUnitMulMonomial_one' : C.IsUnitMulMonomial 1 := ⟨1, isUnit_one, 0, by rw [chartMonomial_zero]; simp⟩

theorem isUnitMulMonomial_mul' {a b : E} (ha : C.IsUnitMulMonomial a) (hb : C.IsUnitMulMonomial b) : C.IsUnitMulMonomial (a * b) := by
  obtain ⟨w, hw, ba, rfl⟩ := ha
  obtain ⟨w', hw', bb, rfl⟩ := hb
  refine ⟨w * w', hw.mul hw', ba + bb, ?_⟩
  rw [chartMonomial_add, Subalgebra.coe_mul]; ring

theorem isUnitMulMonomial_pow {a : E} (ha : C.IsUnitMulMonomial a) (m : ℕ) : C.IsUnitMulMonomial (a ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isUnitMulMonomial_one' C
  | succ m ih => rw [pow_succ]; exact isUnitMulMonomial_mul' C ih ha

theorem isUnitMulMonomial_prod {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, C.IsUnitMulMonomial (f i)) :
    C.IsUnitMulMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitMulMonomial_one' C
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact isUnitMulMonomial_mul' C (hf a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end UnitMon

theorem laurentMonomial_sumElim_zero {E : Type*} [Field E] {r r' : ℕ} (z : Fin r ⊕ Fin r' → E) (al : Fin r' → ℤ) :
    laurentMonomial z (Sum.elim 0 al) = ∏ i, z (.inr i) ^ al i := by
  unfold laurentMonomial
  rw [Fintype.prod_sum_type]
  simp

theorem ite_mul_div_pow_natAbs {E : Type*} [Field E] (a b ups : E) (t : ℤ) :
    (if 0 ≤ t then a * b / ups else a * b * ups) ^ t.natAbs = (a * b) ^ t.natAbs * ups ^ (-t) := by
  split_ifs with ht
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    rw [Int.natAbs_natCast, div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.mp ht))
    rw [hm, Int.natAbs_neg, Int.natAbs_natCast, neg_neg, zpow_natCast, mul_pow]

theorem ite_mul_div_pow_eq {E : Type*} [Field E] (a b ups : E) (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) (hN : 0 < N)
    (hu : ups ^ N = a / b) (t : ℤ) :
    (if 0 ≤ t then a * b / ups else a * b * ups) ^ N =
      if 0 ≤ t then a ^ (N - 1) * b ^ (N + 1) else a ^ (N + 1) * b ^ (N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hups : ups ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hu; exact (div_ne_zero ha hb) hu.symm
  simp only [Nat.add_sub_cancel]
  split_ifs
  · rw [div_pow, mul_pow, hu]; field_simp; ring
  · rw [mul_pow, mul_pow, hu]; field_simp; ring

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D}

theorem zs_mem_chartRing (hR1R : SecondGradingInChart P.chart P.boundaryScale) (b) : scaledBoundary P.chart P.boundaryScale b ∈ P.chart.R :=
  P.chart.R.mul_mem (hR1R.1 b) (by cases b <;> exact Subtype.coe_prop _)

theorem zs_mem_scaledBoundaryNormalization' (hR1R : SecondGradingInChart P.chart P.boundaryScale) (b) : scaledBoundary P.chart P.boundaryScale b ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  refine ((hR1R.2.2.2.1 _).mp ⟨zs_mem_chartRing hR1R b, ?_⟩)
  show scaledBoundary P.chart P.boundaryScale b ∈ IntermediateField.adjoin D.K (Set.range (scaledBoundary P.chart P.boundaryScale))
  exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self b)

theorem zb_mem_sliceScaledNormalization' {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (hR1R : SecondGradingInChart P.chart P.boundaryScale) (b) :
    P.sliceScaledBoundary jH b ∈ P.sliceScaledNormalization jH := by
  have h : P.sliceScaledBoundary jH b = jH ⟨_, zs_mem_chartRing hR1R b⟩ := by
    unfold SliceChoices.sliceScaledBoundary SliceChoices.sliceMapExtendByZero; rw [dif_pos (zs_mem_chartRing hR1R b)]
  rw [h]
  exact Subalgebra.mem_map.mpr ⟨⟨_, zs_mem_chartRing hR1R b⟩, zs_mem_scaledBoundaryNormalization' hR1R b, rfl⟩

theorem sliceBaseRing_le_sliceScaledNormalization' {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) : P.sliceBaseRing jH ≤ P.sliceScaledNormalization jH := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hw
  exact Subalgebra.mem_map.mpr ⟨z, chartRing_inf_field_le_scaledBoundaryNormalization hz, rfl⟩

theorem exists_integral_numerator_monomial_denominator {n ρ : ℕ} (Q : SliceLiftChoices P) (hQ : Q.IsAdmissible n ρ)
    (hIC : IsIntegrallyClosed (P.sliceScaledNormalization Q.sliceMap)) (hAO : P.sliceAffineRing Q.sliceMap ≤ P.sliceScaledNormalization Q.sliceMap)
    (p : Fin Q.sliceChart.c) (kb : Q.sliceAmbient) (al' : Fin D.numBoundary → ℤ) (hkb : kb ∈ P.sliceField Q.sliceMap)
    (hy : Q.sliceChart.y p = kb * laurentMonomial Q.sliceBoundary al') :
    ∃ fb gb : Q.sliceAmbient, fb ∈ P.sliceScaledNormalization Q.sliceMap ∧ (∃ k₀ ∈ P.sliceField Q.sliceMap, fb = k₀ * laurentMonomial (P.sliceScaledBoundary Q.sliceMap) (Sum.elim 0 al')) ∧
      gb ∈ P.sliceAffineRing Q.sliceMap ∧ gb ≠ 0 ∧ Q.sliceChart.IsUnitMulMonomial gb ∧ fb / gb = Q.sliceChart.y p * laurentMonomial Q.unitFactor (-al') := by
  classical
  obtain ⟨hP, -, -, -, -, -, -, hHO, hMP, -, -, hRat, -⟩ := hQ
  obtain ⟨-, -, hR1, hR1R, -, -⟩ := hP
  have hN1 : 0 < P.gradingExponent := hR1.1

  have hups : ∀ i, Q.unitFactor i ≠ 0 := fun i h => by
    have := (hHO.2.2.2.2 i).2.1
    rw [h, zero_pow (by omega)] at this; exact this rfl
  have hn' : ∀ i, Q.sliceBoundary i = Q.unitFactor i * P.sliceScaledBoundary Q.sliceMap (.inr i) := hHO.2.2.2.1

  choose a ha b hb hb0 hab using hMP.2.1
  have ha0 : ∀ i, ((a i : P.sliceAffineRing Q.sliceMap) : Q.sliceAmbient) ≠ 0 := fun i h => by
    apply hMP.1 _ (ha i)
    have : a i = 0 := Subtype.ext h
    rw [this]; exact Q.slicePrime.zero_mem

  obtain ⟨F, G, hFG, -, hFint, hGA, hG0, hGU⟩ := hRat.2.2.2.1.2.2.2 p
  have hMonU : ∀ x ∈ Q.sliceMonomials, Q.sliceChart.IsUnitMulMonomial ((x : P.sliceAffineRing Q.sliceMap) : Q.sliceAmbient) := hRat.2.1.2.2.2.2.2.2.2.1
  set e : Fin D.numBoundary → Q.sliceAmbient := fun i =>
    if 0 ≤ al' i then ((a i : Q.sliceAmbient) * (b i : Q.sliceAmbient)) / Q.unitFactor i else (a i : Q.sliceAmbient) * (b i : Q.sliceAmbient) * Q.unitFactor i with he
  obtain ⟨Dal, hDal⟩ : ∃ Dal : Q.sliceAmbient, Dal = ∏ i, ((a i : Q.sliceAmbient) * (b i : Q.sliceAmbient)) ^ (al' i).natAbs := ⟨_, rfl⟩
  have hDalA : Dal ∈ P.sliceAffineRing Q.sliceMap := hDal ▸ Subalgebra.prod_mem _ (fun i _ =>
    Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (a i).2 (b i).2) _)
  have hDal0 : Dal ≠ 0 := hDal ▸ Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (mul_ne_zero (ha0 i) (hb0 i)))
  have hDalU : Q.sliceChart.IsUnitMulMonomial Dal := hDal ▸ isUnitMulMonomial_prod Q.sliceChart _ _ (fun i _ =>
    isUnitMulMonomial_pow Q.sliceChart (isUnitMulMonomial_mul' Q.sliceChart (hMonU _ (ha i)) (hMonU _ (hb i))) _)

  have heint : ∀ i, IsIntegral (P.sliceAffineRing Q.sliceMap) (e i) := by
    intro i
    refine IsIntegral.of_pow hN1 ?_
    have hpow := ite_mul_div_pow_eq (a i : Q.sliceAmbient) (b i : Q.sliceAmbient) (Q.unitFactor i) (ha0 i) (hb0 i) P.gradingExponent hN1 (hab i) (al' i)
    simp only [he]
    rw [hpow]
    refine isIntegral_subalgebra_of_mem _ ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (a i).2 _) (Subalgebra.pow_mem _ (b i).2 _)
    · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (a i).2 _) (Subalgebra.pow_mem _ (b i).2 _)

  have hzn : laurentMonomial Q.sliceBoundary al' = (∏ i, Q.unitFactor i ^ al' i) * ∏ i, P.sliceScaledBoundary Q.sliceMap (.inr i) ^ al' i := by
    unfold laurentMonomial; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [hn' i, mul_zpow])
  have hzu : laurentMonomial Q.unitFactor (-al') = ∏ i, Q.unitFactor i ^ (-al' i) := rfl
  have hcancel : (∏ i, Q.unitFactor i ^ al' i) * ∏ i, Q.unitFactor i ^ (-al' i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => by rw [← zpow_add₀ (hups i), add_neg_cancel, zpow_zero])
  obtain ⟨fb, hfbdef⟩ : ∃ fb : Q.sliceAmbient, fb = kb * G * Dal * laurentMonomial (P.sliceScaledBoundary Q.sliceMap) (Sum.elim 0 al') := ⟨_, rfl⟩
  have hGK : G ∈ P.sliceField Q.sliceMap := hGA.2
  have hDalK : Dal ∈ P.sliceField Q.sliceMap := hDalA.2

  have hF : F = Q.sliceChart.y p * G := by rw [hFG, div_mul_cancel₀ _ hG0]
  have hfbF : fb = F * ∏ i, e i ^ (al' i).natAbs := by
    have h1 : ∀ i, e i ^ (al' i).natAbs = ((a i : Q.sliceAmbient) * (b i : Q.sliceAmbient)) ^ (al' i).natAbs * Q.unitFactor i ^ (-al' i) :=
      fun i => ite_mul_div_pow_natAbs _ _ _ _
    rw [hfbdef, hF, hy, hzn, laurentMonomial_sumElim_zero, Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib]
    linear_combination (-(kb * G * (∏ i, P.sliceScaledBoundary Q.sliceMap (.inr i) ^ al' i) *
      ∏ i, ((a i : Q.sliceAmbient) * (b i : Q.sliceAmbient)) ^ (al' i).natAbs)) * hcancel +
      (kb * G * ∏ i, P.sliceScaledBoundary Q.sliceMap (.inr i) ^ al' i) * hDal

  have hfbint : IsIntegral (P.sliceAffineRing Q.sliceMap) fb := by
    rw [hfbF]
    refine IsIntegral.mul hFint ?_
    have : (∏ i, e i ^ (al' i).natAbs) ∈ integralClosure (P.sliceAffineRing Q.sliceMap) Q.sliceAmbient :=
      Subalgebra.prod_mem _ (fun i _ => Subalgebra.pow_mem _ (heint i) _)
    exact this
  have hfbint' : IsIntegral (P.sliceScaledNormalization Q.sliceMap) fb := TowerCharts.isIntegral_of_subalgebra_le hAO hfbint

  have hKfr : P.sliceField Q.sliceMap ≤ fractionFieldIn (P.sliceScaledNormalization Q.sliceMap) := adjoin_le_fractionFieldIn (sliceBaseRing_le_sliceScaledNormalization' Q.sliceMap)
  have hfbfr : fb ∈ fractionFieldIn (P.sliceScaledNormalization Q.sliceMap) := by
    rw [hfbdef, laurentMonomial_sumElim_zero]
    refine IntermediateField.mul_mem _ (IntermediateField.mul_mem _ (IntermediateField.mul_mem _ (hKfr hkb)
      (mem_fractionFieldIn_of_mem (hAO hGA))) (mem_fractionFieldIn_of_mem (hAO hDalA))) ?_
    exact IntermediateField.prod_mem _ (fun i _ => zpow_mem (mem_fractionFieldIn_of_mem (zb_mem_sliceScaledNormalization' Q.sliceMap hR1R _)) _)
  have hfbO : fb ∈ P.sliceScaledNormalization Q.sliceMap := mem_of_isIntegral_of_mem_fractionFieldIn _ hfbfr hfbint'
  refine ⟨fb, G * Dal, hfbO, ⟨kb * G * Dal, (P.sliceField Q.sliceMap).mul_mem ((P.sliceField Q.sliceMap).mul_mem hkb hGK) hDalK, hfbdef⟩,
    Subalgebra.mul_mem _ hGA hDalA, mul_ne_zero hG0 hDal0, isUnitMulMonomial_mul' Q.sliceChart hGU hDalU, ?_⟩

  rw [hfbdef, hy, hzn, hzu, laurentMonomial_sumElim_zero]
  have h1 : kb * G * Dal * (∏ i, P.sliceScaledBoundary Q.sliceMap (.inr i) ^ al' i) / (G * Dal) = kb * ∏ i, P.sliceScaledBoundary Q.sliceMap (.inr i) ^ al' i := by
    field_simp
  rw [h1]
  linear_combination (-(kb * ∏ i, P.sliceScaledBoundary Q.sliceMap (.inr i) ^ al' i)) * hcancel

end

end Foliation.AllRanks.Local.Slicing
