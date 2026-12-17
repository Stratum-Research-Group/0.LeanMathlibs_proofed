import Foliation.AllRanks.Local.TowerCharts.MonomialMatrixInvertible

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

def IsIntegralDivUnitMonomial (C : RationalChart D) (c α s : E) : Prop :=
  (α ∈ C.chartGaloisExtension ∧ IsIntegral D.A α) ∧ s ∈ D.A ∧ s ≠ 0 ∧ c = α / s ∧
    ∃ (u : E) (e : Fin C.r → ℕ), u ∈ C.S ∧ u ≠ 0 ∧ u⁻¹ ∈ C.S ∧ s = u * ∏ i, C.xPrimeE i ^ e i

theorem isUnitMulLaurentMonomial_of_isUnitMulMonomial {z : E} (h : C.IsUnitMulMonomial z) : C.IsUnitMulLaurentMonomial z := by
  obtain ⟨w, hw, b, rfl⟩ := h
  exact ⟨w, hw, fun i => (b i : ℤ), by rw [monomial_eq_laurentMonomial]⟩

theorem isUnitMulLaurentMonomial_mul (hA : C.MonomialCondition) {z z' : E} (h : C.IsUnitMulLaurentMonomial z) (h' : C.IsUnitMulLaurentMonomial z') :
    C.IsUnitMulLaurentMonomial (z * z') := by
  obtain ⟨w, hw, b, rfl⟩ := h
  obtain ⟨w', hw', b', rfl⟩ := h'
  refine ⟨w * w', hw.mul hw', b + b', ?_⟩
  rw [laurentMonomial_add hA]; push_cast; ring

theorem isUnitMulLaurentMonomial_laurentMonomial (b : Fin C.r → ℤ) : C.IsUnitMulLaurentMonomial (C.laurentMonomial b) := ⟨1, isUnit_one, b, by simp⟩

theorem isUnitMulLaurentMonomial_of_isUnit {w : C.R} (hw : IsUnit w) : C.IsUnitMulLaurentMonomial (w : E) := ⟨w, hw, 0, by simp [RationalChart.laurentMonomial]⟩

theorem isUnitMulMonomial_of_isUnitMulLaurentMonomial [CharZero k] (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (hA : C.MonomialCondition) {z : E} (hz : z ∈ C.R)
    (h : C.IsUnitMulLaurentMonomial z) : C.IsUnitMulMonomial z := by
  obtain ⟨w, hw, b, hzb⟩ := h
  obtain ⟨b', -, w', hw', hz'⟩ := isUnitMulMonomial_of_pow_eq_unit_mul_monomial hH hA hz one_pos hw b (by rw [pow_one]; exact hzb)
  exact ⟨w', hw', b', hz'⟩

theorem laurentMonomial_neg (hA : C.MonomialCondition) (b : Fin C.r → ℤ) : C.laurentMonomial (-b) = (C.laurentMonomial b)⁻¹ := by
  have h := laurentMonomial_add hA (-b) b
  rw [neg_add_cancel] at h
  have h0 : C.laurentMonomial 0 = 1 := by simp [RationalChart.laurentMonomial]
  rw [h0] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem exists_S_unit_mul_of_isUnitMulMonomial_of_mem_A [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {s : E} (hs : s ∈ D.A)
    (hU : C.IsUnitMulMonomial s) : ∃ (u : E) (e : Fin C.r → ℕ), u ∈ C.S ∧ u ≠ 0 ∧ u⁻¹ ∈ C.S ∧ s = u * ∏ i, C.xPrimeE i ^ e i := by
  obtain ⟨w, hw, b, hsb⟩ := hU
  have hxm0 : C.monomial b ≠ 0 := by rw [monomial_eq_laurentMonomial]; exact laurentMonomial_ne_zero hR.2.1 _
  have hwK : (w : E) ∈ C.chartGaloisExtension := by
    have : (w : E) = s / C.monomial b := by rw [hsb, mul_div_cancel_right₀ _ hxm0]
    rw [this]; exact C.chartGaloisExtension.div_mem (mem_Ktil_of_mem_K (hV.A_subset_K hs)) (monomial_mem_Ktil b)
  have hwS : (w : E) ∈ C.S := ⟨w.2, hwK⟩
  exact ⟨w, b, hwS, fun h0 => hw.ne_zero (Subtype.ext h0), inv_mem_S_of_isUnit_R hwS hw, hsb⟩

theorem isIntegralDivUnitMonomial_of_eq_div [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {c α s : E} (hαK : α ∈ C.chartGaloisExtension)
    (hαi : IsIntegral D.A α) (hs : s ∈ D.A) (hU : C.IsUnitMulMonomial s) (hc : c = α / s) : IsIntegralDivUnitMonomial C c α s :=
  ⟨⟨hαK, hαi⟩, hs, isUnitMulMonomial_ne_zero hR.2.1 hU, hc, exists_S_unit_mul_of_isUnitMulMonomial_of_mem_A hV hR hs hU⟩

theorem exists_div_of_isAdmissibleQuotient_of_mem_K [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hzK : z ∈ D.K) (hQ : C.IsAdmissibleQuotient z) :
    ∃ f g : E, z = f / g ∧ f ∈ D.A ∧ g ∈ D.A ∧ g ≠ 0 ∧ C.IsUnitMulMonomial g := by
  obtain ⟨f, g, hfg, -, hfi, hgA, hg0, hgU⟩ := hQ
  have hfK : f ∈ D.K := by
    have : f = z * g := by rw [hfg, div_mul_cancel₀ _ hg0]
    rw [this]; exact D.K.mul_mem hzK (hV.A_subset_K hgA)
  exact ⟨f, g, hfg, mem_A_of_mem_K_of_isIntegral hV hfK hfi, hgA, hg0, hgU⟩

theorem exists_isIntegralDivUnitMonomial_tt [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (j : Fin C.d) :
    ∃ α s, IsIntegralDivUnitMonomial C (C.transcendenceBasis j) α s := by
  obtain ⟨f, g, hfg, hfA, hgA, hg0, hgU⟩ := exists_div_of_isAdmissibleQuotient_of_mem_K hV (tt_mem_K hV hR j) (hR.2.2.2.1.2.1 j)
  exact ⟨f, g, isIntegralDivUnitMonomial_of_eq_div hV hR (mem_Ktil_of_mem_K (hV.A_subset_K hfA)) (isIntegral_self_of_mem D.A hfA) hgA hgU hfg⟩

theorem exists_isIntegralDivUnitMonomial_xPrimeE [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (i : Fin C.r) :
    ∃ α s, IsIntegralDivUnitMonomial C (C.xPrimeE i) α s := by
  classical
  have hA := hR.2.1
  obtain ⟨Q, hQA, hQ0, hQU, hQi⟩ := exists_isUnitMulMonomial_mul_laurentMonomial_isIntegral hV hR (fun l => if l = i then 1 else 0)
  have hx : C.laurentMonomial (fun l => if l = i then 1 else 0) = C.xPrimeE i := by
    simp only [RationalChart.laurentMonomial]
    rw [Finset.prod_eq_single i]
    · simp [RationalChart.xPrimeE]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hx] at hQi
  refine ⟨Q * C.xPrimeE i, Q, isIntegralDivUnitMonomial_of_eq_div hV hR (C.chartGaloisExtension.mul_mem (mem_Ktil_of_mem_K (hV.A_subset_K hQA)) (xPrimeE_mem_Ktil i)) hQi hQA hQU ?_⟩
  field_simp

theorem exists_isIntegralDivUnitMonomial_sigmaE [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hC : D.StandingConventions) (hR : C.IsOfRationalType) (i : Fin D.numBoundary) :
    ∃ α s, IsIntegralDivUnitMonomial C (C.sigmaE i) α s := by
  have hA := hR.2.1
  obtain ⟨si, hsiM, hsii⟩ := hC.1 i
  have hsiU : C.IsUnitMulMonomial (si : E) := hA.2.2.2.2.2.2.2.1 si hsiM
  obtain ⟨Q, hQA, hQ0, hQU, hQi⟩ := exists_isUnitMulMonomial_mul_laurentMonomial_isIntegral hV hR (-C.boundaryExponent i)
  have hsi0 : (si : E) ≠ 0 := isUnitMulMonomial_ne_zero hA hsiU
  refine ⟨((si : E) * D.n i) * (Q * C.laurentMonomial (-C.boundaryExponent i)), (si : E) * Q, isIntegralDivUnitMonomial_of_eq_div hV hR ?_ (hsii.mul hQi)
    (D.A.mul_mem si.2 hQA) (isUnitMulMonomial_mul hsiU hQU) ?_⟩
  · exact C.chartGaloisExtension.mul_mem (C.chartGaloisExtension.mul_mem (mem_Ktil_of_mem_K (hV.A_subset_K si.2)) (n_mem_Ktil i))
      (C.chartGaloisExtension.mul_mem (mem_Ktil_of_mem_K (hV.A_subset_K hQA)) (laurentMonomial_mem_Ktil _))
  · rw [sigmaE_eq_n_div_laurentMonomial hA i, laurentMonomial_neg hA]
    field_simp

theorem exists_isUnitMulMonomial_mul_a_isIntegral [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (p : Fin C.c) (ha : C.center p ≠ 0) :
    ∃ sa ∈ D.A, sa ≠ 0 ∧ C.IsUnitMulMonomial sa ∧ IsIntegral D.A (sa * C.center p) := by
  classical
  obtain ⟨hCh, hA, hB, hQ, -⟩ := hR
  obtain ⟨-, -, hrest⟩ := hB p
  rcases hrest with h | ⟨-, heK, -, hirr, hroot, -, hlc, -⟩
  · exact absurd h ha

  have hqe : ∀ l, ∃ f g : E, C.centerParam p l = f / g ∧ f ∈ D.A ∧ g ∈ D.A ∧ g ≠ 0 ∧ C.IsUnitMulMonomial g := fun l =>
    exists_div_of_isAdmissibleQuotient_of_mem_K hV (heK l) (hQ.2.2.1 p ha l)
  choose fe ge hfge hfeA hgeA hge0 hgeU using hqe
  let G : E := ∏ l, ge l
  have hGA : G ∈ D.A := Subalgebra.prod_mem _ (fun l _ => hgeA l)
  have hG0 : G ≠ 0 := Finset.prod_ne_zero_iff.2 (fun l _ => hge0 l)
  have hGU : C.IsUnitMulMonomial G := isUnitMulMonomial_prod _ _ (fun l _ => hgeU l)

  have hden : ∀ z ∈ Algebra.adjoin k (Set.range (C.centerParam p)), ∃ N : ℕ, G ^ N * z ∈ D.A := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      refine ⟨1, ?_⟩
      have : G ^ 1 * C.centerParam p l = (∏ l' ∈ Finset.univ.erase l, ge l') * fe l := by
        rw [pow_one, hfge l]
        simp only [G]
        rw [← Finset.mul_prod_erase Finset.univ ge (Finset.mem_univ l)]
        field_simp [hge0 l]
      rw [this]
      exact D.A.mul_mem (Subalgebra.prod_mem _ (fun l' _ => hgeA l')) (hfeA l)
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact D.A.algebraMap_mem r⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨N1, h1⟩ := ihx
      obtain ⟨N2, h2⟩ := ihy
      refine ⟨N1 + N2, ?_⟩
      have : G ^ (N1 + N2) * (x + y) = G ^ N2 * (G ^ N1 * x) + G ^ N1 * (G ^ N2 * y) := by ring
      rw [this]
      exact D.A.add_mem (D.A.mul_mem (Subalgebra.pow_mem _ hGA _) h1) (D.A.mul_mem (Subalgebra.pow_mem _ hGA _) h2)
    | mul x y _ _ ihx ihy =>
      obtain ⟨N1, h1⟩ := ihx
      obtain ⟨N2, h2⟩ := ihy
      refine ⟨N1 + N2, ?_⟩
      have : G ^ (N1 + N2) * (x * y) = (G ^ N1 * x) * (G ^ N2 * y) := by ring
      rw [this]; exact D.A.mul_mem h1 h2
  have hdenP : ∀ i, ∃ N : ℕ, G ^ N * ((C.centerPoly p).coeff i : E) ∈ D.A := fun i => hden _ ((C.centerPoly p).coeff i).2
  choose Ni hNi using hdenP
  let N : ℕ := ∑ i ∈ Finset.range ((C.centerPoly p).natDegree + 1), Ni i
  have hN : ∀ i, G ^ N * ((C.centerPoly p).coeff i : E) ∈ D.A := by
    intro i
    by_cases hi : i ≤ (C.centerPoly p).natDegree
    · have hle : Ni i ≤ N := Finset.single_le_sum (f := Ni) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have : G ^ N * ((C.centerPoly p).coeff i : E) = G ^ (N - Ni i) * (G ^ Ni i * ((C.centerPoly p).coeff i : E)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [this]; exact D.A.mul_mem (Subalgebra.pow_mem _ hGA _) (hNi i)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; simp

  let PE : Polynomial E := (C.centerPoly p).map (algebraMap _ E)
  have hPE0 : PE ≠ 0 := (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hirr.ne_zero
  let q : Polynomial E := Polynomial.C (G ^ N) * PE
  have hql : q ∈ Polynomial.lifts (algebraMap D.A E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    simp only [q, PE, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    exact ⟨⟨_, hN i⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).1 hql
  have hinj : Function.Injective (algebraMap D.A E) := Subtype.val_injective
  have hlc' : algebraMap D.A E q'.leadingCoeff = G ^ N * PE.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_map_of_injective hinj, hq']
    simp only [q, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hev : Polynomial.aeval (C.center p) q' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq']
    simp only [q, PE, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← Polynomial.aeval_def, hroot,
      mul_zero]
  have hint := isIntegral_leadingCoeff_smul q' (C.center p) hev
  refine ⟨algebraMap D.A E q'.leadingCoeff, q'.leadingCoeff.2, ?_, ?_, ?_⟩
  · rw [hlc']
    exact mul_ne_zero (pow_ne_zero _ hG0) (Polynomial.leadingCoeff_ne_zero.2 hPE0)
  · apply isUnitMulMonomial_of_isUnitMulLaurentMonomial hCh.isHenselizationAtOrigin hA (A_le_R_of_isChart hCh q'.leadingCoeff.2)
    show C.IsUnitMulLaurentMonomial (algebraMap D.A E q'.leadingCoeff)
    rw [hlc']
    exact isUnitMulLaurentMonomial_mul hA (isUnitMulLaurentMonomial_of_isUnitMulMonomial (isUnitMulMonomial_pow hGU N)) hlc
  · have : q'.leadingCoeff • C.center p = algebraMap D.A E q'.leadingCoeff * C.center p := Algebra.smul_def _ _
    rwa [this] at hint

theorem exists_isIntegralDivUnitMonomial_uE [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (p : Fin C.c) :
    ∃ α s, IsIntegralDivUnitMonomial C (C.uE p) α s := by
  have hA := hR.2.1
  have hB := hR.2.2.1
  obtain ⟨f, g, hfg, hfh, hfi, hgA, hg0, hgU⟩ := hR.2.2.2.1.2.2.2 p
  obtain ⟨Q, hQA, hQ0, hQU, hQi⟩ := exists_isUnitMulMonomial_mul_laurentMonomial_isIntegral hV hR (-C.radiusExponent p)
  have hfK : f ∈ C.chartGaloisExtension := mem_Ktil_of_isHomogeneous hfh
  have hxr0 := laurentMonomial_ne_zero hA (C.radiusExponent p)
  have hQK : Q * C.laurentMonomial (-C.radiusExponent p) ∈ C.chartGaloisExtension :=
    C.chartGaloisExtension.mul_mem (mem_Ktil_of_mem_K (hV.A_subset_K hQA)) (laurentMonomial_mem_Ktil _)
  by_cases ha : C.center p = 0
  · refine ⟨f * (Q * C.laurentMonomial (-C.radiusExponent p)), g * Q, isIntegralDivUnitMonomial_of_eq_div hV hR (C.chartGaloisExtension.mul_mem hfK hQK) (hfi.mul hQi)
      (D.A.mul_mem hgA hQA) (isUnitMulMonomial_mul hgU hQU) ?_⟩
    rw [uE_eq_sub_div_laurentMonomial hA hB p, ha, sub_zero, hfg, laurentMonomial_neg hA]
    field_simp
  · obtain ⟨sa, hsaA, hsa0, hsaU, hsai⟩ := exists_isUnitMulMonomial_mul_a_isIntegral hV hR p ha
    have haK := a_mem_Ktil (C := C) hB p
    have hsaK : sa ∈ C.chartGaloisExtension := mem_Ktil_of_mem_K (hV.A_subset_K hsaA)
    have hgK : g ∈ C.chartGaloisExtension := mem_Ktil_of_mem_K (hV.A_subset_K hgA)
    refine ⟨(sa * f - g * (sa * C.center p)) * (Q * C.laurentMonomial (-C.radiusExponent p)), g * sa * Q, isIntegralDivUnitMonomial_of_eq_div hV hR ?_ ?_
      (D.A.mul_mem (D.A.mul_mem hgA hsaA) hQA) (isUnitMulMonomial_mul (isUnitMulMonomial_mul hgU hsaU) hQU) ?_⟩
    · exact C.chartGaloisExtension.mul_mem (C.chartGaloisExtension.sub_mem (C.chartGaloisExtension.mul_mem hsaK hfK)
        (C.chartGaloisExtension.mul_mem hgK (C.chartGaloisExtension.mul_mem hsaK haK))) hQK
    · exact ((( isIntegral_self_of_mem D.A hsaA).mul hfi).sub ((isIntegral_self_of_mem D.A hgA).mul hsai)).mul hQi
    · rw [uE_eq_sub_div_laurentMonomial hA hB p, hfg, laurentMonomial_neg hA]
      field_simp

end Chart

end Foliation.AllRanks.Local.TowerCharts
