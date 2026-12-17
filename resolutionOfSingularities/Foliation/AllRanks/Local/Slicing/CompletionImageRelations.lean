import Foliation.AllRanks.Local.Slicing.SliceListNonzeroDegreeFactor

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts

section Img

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

noncomputable abbrev fracImageOfChart (z : P.chart.R) : Q.ExtendedFractionField := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap z))

noncomputable abbrev fracImageOfSliceChart (z : Q.sliceChart.R) : Q.ExtendedFractionField := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap z))

theorem imgF_fracImageOfChart (z : P.chart.R) : Q.IsFractionImage (z : E) (fracImageOfChart Q z) :=
  ⟨z, 1, by simp, by simp, by simp⟩

theorem imgF_mul {z z' : E} {x x' : Q.ExtendedFractionField} (h : Q.IsFractionImage z x) (h' : Q.IsFractionImage z' x') : Q.IsFractionImage (z * z') (x * x') := by
  obtain ⟨a, b, hb, rfl, hx⟩ := h
  obtain ⟨a', b', hb', rfl, hx'⟩ := h'
  refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', by simp [div_mul_div_comm], ?_⟩
  simp only [map_mul]; rw [hx, hx']; ring

theorem imgF_inv {z : E} {x : Q.ExtendedFractionField} (h : Q.IsFractionImage z x) (hz : z ≠ 0) (hx : x ≠ 0) : Q.IsFractionImage z⁻¹ x⁻¹ := by
  obtain ⟨a, b, hb, rfl, hx'⟩ := h
  have ha : (a : E) ≠ 0 := fun h0 => hz (by rw [h0, zero_div])
  refine ⟨b, a, ha, by rw [inv_div], ?_⟩
  rw [hx', mul_assoc, mul_inv_cancel₀ hx, mul_one]

theorem imgF_one : Q.IsFractionImage 1 1 := by
  simpa [fracImageOfChart] using imgF_fracImageOfChart Q 1

theorem imgF_pow {z : E} {x : Q.ExtendedFractionField} (h : Q.IsFractionImage z x) (m : ℕ) : Q.IsFractionImage (z ^ m) (x ^ m) := by
  induction m with
  | zero => simpa using imgF_one Q
  | succ m ih => rw [pow_succ, pow_succ]; exact imgF_mul Q ih h

theorem imgF_zpow {z : E} {x : Q.ExtendedFractionField} (h : Q.IsFractionImage z x) (hz : z ≠ 0) (hx : x ≠ 0) (m : ℤ) :
    Q.IsFractionImage (z ^ m) (x ^ m) := by
  cases m with
  | ofNat m => simpa using imgF_pow Q h m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]
    exact imgF_inv Q (imgF_pow Q h (m + 1)) (pow_ne_zero _ hz) (pow_ne_zero _ hx)

theorem imgF_prod {ι : Type*} (s : Finset ι) (z : ι → E) (x : ι → Q.ExtendedFractionField) (h : ∀ i ∈ s, Q.IsFractionImage (z i) (x i)) :
    Q.IsFractionImage (∏ i ∈ s, z i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using imgF_one Q
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact imgF_mul Q (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem isSliceFractionImage_fracImageOfSliceChart (z : Q.sliceChart.R) : Q.IsSliceFractionImage (z : Q.sliceAmbient) (fracImageOfSliceChart Q z) :=
  ⟨z, 1, by simp, by simp, by simp⟩

theorem isSliceFractionImage_mul {z z' : Q.sliceAmbient} {x x' : Q.ExtendedFractionField} (h : Q.IsSliceFractionImage z x) (h' : Q.IsSliceFractionImage z' x') :
    Q.IsSliceFractionImage (z * z') (x * x') := by
  obtain ⟨a, b, hb, rfl, hx⟩ := h
  obtain ⟨a', b', hb', rfl, hx'⟩ := h'
  refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', by simp [div_mul_div_comm], ?_⟩
  simp only [map_mul]; rw [hx, hx']; ring

theorem isSliceFractionImage_inv {z : Q.sliceAmbient} {x : Q.ExtendedFractionField} (h : Q.IsSliceFractionImage z x) (hz : z ≠ 0) (hx : x ≠ 0) : Q.IsSliceFractionImage z⁻¹ x⁻¹ := by
  obtain ⟨a, b, hb, rfl, hx'⟩ := h
  have ha : (a : Q.sliceAmbient) ≠ 0 := fun h0 => hz (by rw [h0, zero_div])
  refine ⟨b, a, ha, by rw [inv_div], ?_⟩
  rw [hx', mul_assoc, mul_inv_cancel₀ hx, mul_one]

theorem isSliceFractionImage_one : Q.IsSliceFractionImage 1 1 := by
  simpa [fracImageOfSliceChart] using isSliceFractionImage_fracImageOfSliceChart Q 1

theorem isSliceFractionImage_pow {z : Q.sliceAmbient} {x : Q.ExtendedFractionField} (h : Q.IsSliceFractionImage z x) (m : ℕ) : Q.IsSliceFractionImage (z ^ m) (x ^ m) := by
  induction m with
  | zero => simpa using isSliceFractionImage_one Q
  | succ m ih => rw [pow_succ, pow_succ]; exact isSliceFractionImage_mul Q ih h

theorem isSliceFractionImage_zpow {z : Q.sliceAmbient} {x : Q.ExtendedFractionField} (h : Q.IsSliceFractionImage z x) (hz : z ≠ 0) (hx : x ≠ 0) (m : ℤ) :
    Q.IsSliceFractionImage (z ^ m) (x ^ m) := by
  cases m with
  | ofNat m => simpa using isSliceFractionImage_pow Q h m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]
    exact isSliceFractionImage_inv Q (isSliceFractionImage_pow Q h (m + 1)) (pow_ne_zero _ hz) (pow_ne_zero _ hx)

theorem isSliceFractionImage_prod {ι : Type*} (s : Finset ι) (z : ι → Q.sliceAmbient) (x : ι → Q.ExtendedFractionField) (h : ∀ i ∈ s, Q.IsSliceFractionImage (z i) (x i)) :
    Q.IsSliceFractionImage (∏ i ∈ s, z i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSliceFractionImage_one Q
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact isSliceFractionImage_mul Q (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem fracImageOfSliceChart_ne_zero (hθ : Function.Injective (fun z : Q.sliceChart.R => Q.completionInclusion (Q.sliceCompletionMap z))) {w : Q.sliceChart.R} (hw : w ≠ 0) :
    fracImageOfSliceChart Q w ≠ 0 := by
  intro h0
  rw [IsFractionRing.to_map_eq_zero_iff] at h0
  exact hw (hθ (by simpa using h0))

theorem isSliceFractionImage_unique (hθ : Function.Injective (fun z : Q.sliceChart.R => Q.completionInclusion (Q.sliceCompletionMap z))) {z : Q.sliceAmbient} {x x' : Q.ExtendedFractionField}
    (h : Q.IsSliceFractionImage z x) (h' : Q.IsSliceFractionImage z x') : x = x' := by
  obtain ⟨a, b, hb, hz, hx⟩ := h
  obtain ⟨a', b', hb', hz', hx'⟩ := h'
  have hb0 : b ≠ 0 := fun h0 => hb (by rw [h0]; rfl)
  have hb0' : b' ≠ 0 := fun h0 => hb' (by rw [h0]; rfl)
  have hcross : a * b' = a' * b := by
    apply Subtype.ext
    rw [hz, div_eq_div_iff hb hb'] at hz'
    simpa using hz'
  have e1 := congrArg (fracImageOfSliceChart Q) hcross
  simp only [fracImageOfSliceChart, map_mul] at e1
  apply mul_left_cancel₀ (mul_ne_zero (fracImageOfSliceChart_ne_zero Q hθ hb0) (fracImageOfSliceChart_ne_zero Q hθ hb0'))
  simp only [fracImageOfSliceChart] at hx hx' ⊢
  linear_combination e1 - (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap b'))) * hx +
    (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap b))) * hx'

theorem completionLaurentMonomial_add (hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0) (b b' : Fin Q.sliceChart.r → ℤ) :
    Q.completionLaurentMonomial (b + b') = Q.completionLaurentMonomial b * Q.completionLaurentMonomial b' := by
  unfold SliceLiftChoices.completionLaurentMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => by rw [Pi.add_apply, zpow_add₀ (hX j)])

theorem completionLaurentMonomial_neg (b : Fin Q.sliceChart.r → ℤ) :
    Q.completionLaurentMonomial (-b) = (Q.completionLaurentMonomial b)⁻¹ := by
  unfold SliceLiftChoices.completionLaurentMonomial
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl (fun j _ => by rw [Pi.neg_apply, zpow_neg])

theorem completionLaurentMonomial_ne_zero (hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0) (b : Fin Q.sliceChart.r → ℤ) :
    Q.completionLaurentMonomial b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (hX j))

theorem completionLaurentMonomial_natCast' (b : Fin Q.sliceChart.r → ℕ) :
    Q.completionLaurentMonomial (fun j => (b j : ℤ)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionMonomial b) := by
  unfold SliceLiftChoices.completionLaurentMonomial SliceLiftChoices.completionMonomial
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _ => by rw [zpow_natCast, map_pow])

theorem isSliceFractionImage_laurentMonomial (hxp : ∀ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0)
    (hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0) (b : Fin Q.sliceChart.r → ℤ) :
    Q.IsSliceFractionImage (Q.sliceChart.laurentMonomial b) (Q.completionLaurentMonomial b) := by
  unfold RationalChart.laurentMonomial SliceLiftChoices.completionLaurentMonomial
  exact isSliceFractionImage_prod Q _ _ _ (fun j _ => isSliceFractionImage_zpow Q (isSliceFractionImage_fracImageOfSliceChart Q (Q.sliceChart.monomialParam j)) (hxp j) (hX j) (b j))

end Img

section Delta

theorem exists_mem_pow_mul_unit_laurentMonomial_eq {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    {r : ℕ} (xb : Fin r → A) (hx : ∀ j, xb j ≠ 0) (be : Fin r → ℕ) (hbe : ∀ j, 1 ≤ be j) (N m : ℕ)
    (L : Fin r → ℤ) (hL : ∀ j, L j + m ≤ N + 1) (t u : A) (hu : IsUnit u) :
    ∃ δ ∈ Ideal.span {∏ j, xb j} ^ m,
      algebraMap A K δ * (algebraMap A K u * ∏ j, algebraMap A K (xb j) ^ L j) =
        algebraMap A K ((∏ j, xb j ^ be j) ^ (N + 1) * t) := by
  have hX : ∀ j, algebraMap A K (xb j) ≠ 0 := fun j h0 =>
    hx j ((IsFractionRing.to_map_eq_zero_iff).mp h0)
  set e : Fin r → ℕ := fun j => ((((N + 1) * be j : ℕ) : ℤ) - L j).toNat with he
  have hge : ∀ j, ((N + 1) * be j : ℕ) ≥ N + 1 := fun j => Nat.le_mul_of_pos_right _ (hbe j)
  have he_eq : ∀ j, (e j : ℤ) = (((N + 1) * be j : ℕ) : ℤ) - L j := fun j => by
    simp only [he]; rw [Int.toNat_of_nonneg]; have := hge j; have := hL j; omega
  have hem : ∀ j, m ≤ e j := fun j => by
    have h1 := he_eq j; have := hge j; have := hL j; omega
  refine ⟨↑hu.unit⁻¹ * t * ((∏ j, xb j) ^ m * ∏ j, xb j ^ (e j - m)), ?_, ?_⟩
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨↑hu.unit⁻¹ * t * ∏ j, xb j ^ (e j - m), by ring⟩
  · have hprod : (∏ j, xb j) ^ m * ∏ j, xb j ^ (e j - m) = ∏ j, xb j ^ e j := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun j _ => by rw [← pow_add, Nat.add_sub_cancel' (hem j)])
    rw [hprod]
    have hu' : algebraMap A K (↑hu.unit⁻¹ : A) * algebraMap A K u = 1 := by
      rw [← map_mul]; simp
    have hmon : (∏ j, algebraMap A K (xb j) ^ e j) * ∏ j, algebraMap A K (xb j) ^ L j =
        ∏ j, algebraMap A K (xb j) ^ ((N + 1) * be j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [← zpow_natCast, ← zpow_add₀ (hX j), he_eq j, sub_add_cancel, zpow_natCast]
    simp only [map_mul, map_prod, map_pow]
    rw [← Finset.prod_pow]
    simp only [← pow_mul]
    have : ∀ j, ((be j) * (N + 1)) = (N + 1) * be j := fun j => by ring
    simp only [this]
    rw [← hmon]
    linear_combination (algebraMap A K t * (∏ j, algebraMap A K (xb j) ^ e j) *
      ∏ j, algebraMap A K (xb j) ^ L j) * hu'

end Delta

end

end Foliation.AllRanks.Local.Slicing
