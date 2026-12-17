import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootInHenselization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

theorem isSeparable_of_subfield (F L : IntermediateField C Ω) (hL : (L : Set Ω) ⊆ henselization w F) {a : Ω}
    (ha : IsSeparable L a) : IsSeparable F a := by
  let S := separableClosure F Ω
  let φ : L →+* S :=
    { toFun := fun x => ⟨x, (mem_separableClosure_iff).2 (hL x.2).1⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hS : IsSeparable S a := by
    refine Polynomial.Separable.of_dvd (Polynomial.Separable.map ha (f := φ)) (minpoly.dvd S a ?_)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap S Ω).comp φ = algebraMap L Ω := by ext x; rfl
    rw [hcomp, ← Polynomial.aeval_def, minpoly.aeval]
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable (F := F) (E := S) hS

theorem henselization_subset (F L : IntermediateField C Ω) (hL : (L : Set Ω) ⊆ henselization w F) :
    henselization w L ⊆ henselization w F := by
  intro a ha
  refine ⟨isSeparable_of_subfield F L hL ha.1, fun ε hε => ?_⟩
  obtain ⟨c, hc, hac⟩ := ha.2 ε hε
  obtain ⟨d, hd, hcd⟩ := (hL hc).2 ε hε
  refine ⟨d, hd, ?_⟩
  have hsplit : a - d = (a - c) + (c - d) := by ring
  rw [hsplit]
  exact w.map_add_lt hac hcd

theorem eval_mem_integers {s : ℕ} (W : Fin s → Ω) (K : IntermediateField C Ω) (hW : ∀ j, W j ∈ K)
    (Q : MvPolynomial (Fin s) C) : evalWeight C W Q ∈ K := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [evalWeight] using K.algebraMap_mem a
  | add P Q hP hQ => simpa [evalWeight] using add_mem hP hQ
  | mul_X P j hP => simpa [evalWeight] using mul_mem hP (hW j)

theorem valuation_eval_le_one {s : ℕ} (W : Fin s → Ω) (hW : ∀ j, w (W j) ≤ 1) (Q : MvPolynomial (Fin s) C)
    (hQ : ∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) : w (evalWeight C W Q) ≤ 1 := by
  show w (MvPolynomial.aeval W Q) ≤ 1
  conv_lhs => rw [Q.as_sum, map_sum]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine mul_le_one' (hQ d) (Finset.prod_le_one' fun j _ => ?_)
  rw [map_pow]
  exact pow_le_one' (hW j) _

theorem norm_generator {r s : ℕ} {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} (hsh : IsSemistableShape w C x W θ)
    (j : Fin s) : w (W j) = 1 := by
  classical
  have h := hsh.2.1 (MvPolynomial.X j) (fun d => ?_) ⟨Finsupp.single j 1, ?_⟩
  · simpa [evalWeight] using h
  · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  · rw [MvPolynomial.coeff_X]; simp

theorem isSimpleRoot_root {r s : ℕ} {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} (hsh : IsSemistableShape w C x W θ)
    (K : IntermediateField C Ω) (hW : ∀ j, W j ∈ K) : rootInHenselization w K θ := by
  obtain ⟨-, P, hPc, hlc, hroot, hder⟩ := hsh.2.2.1
  set lc := evalWeight C W P.leadingCoeff with hlc'
  have hlc0 : lc ≠ 0 := fun h => by rw [h, map_zero] at hlc; exact zero_ne_one hlc
  set Pm := P.map (evalWeight C W) with hPm
  have hPmlc : Pm.leadingCoeff = lc := leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc0
  refine ⟨Polynomial.C lc⁻¹ * Pm, monic_C_mul_of_mul_leadingCoeff_eq_one ?_, fun i => ?_, ?_, ?_⟩
  · rw [hPmlc, inv_mul_cancel₀ hlc0]
  · rw [coeff_C_mul, hPm, coeff_map]
    refine ⟨mul_mem (inv_mem (eval_mem_integers W K hW _)) (eval_mem_integers W K hW _), ?_⟩
    rw [map_mul, map_inv₀, hlc, inv_one, one_mul]
    exact valuation_eval_le_one W (fun j => (norm_generator hsh j).le) _ (hPc i)
  · rw [eval_mul, eval_C, hroot, mul_zero]
  · rw [derivative_C_mul, eval_mul, eval_C, map_mul, map_inv₀, hlc, inv_one, one_mul]
    exact hder

end

theorem isRoot_of_directLimit (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hc : localUniformizationDatum p w C) : direction p w C := by
  classical
  intro hp hS r s x W θ hsh F1 F2 hm1 hm2
  have : IsAlgClosed C := hS.2.2.2.1
  obtain ⟨N1, x1, θ1, hT1, hF1⟩ := hm1
  obtain ⟨N2, x2, θ2, hT2, hF2⟩ := hm2
  have hN2 : ¬ p ∣ N2 := (Nat.Prime.coprime_iff_not_dvd hp).1 hT2.2.1.symm
  have hWF1 : ∀ j, W j ∈ F1 := fun j => mem_of_mem_baseField w _ F1 hF1 (generator_mem_baseField C x1 W θ1 j)
  obtain ⟨x'', θ'', F3, hroot, hT3, hF3, h13, hRootTransfer⟩ :=
    hc hp hS r s x W θ hsh N1 x1 θ1 F1 hT1 hF1 N2 hT2.1 hN2 {θ2} (by
      intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      exact isSimpleRoot_root hT2.2.2.2.1 F1 hWF1)
  have hx'' : ∀ i, x'' i ∈ F3 := fun i => mem_of_mem_baseField w _ F3 hF3 (variable_mem_baseField C x'' W θ'' i)
  have hx2 : ∀ i, x2 i ∈ F3 := by
    intro i
    have hx0 : x'' i ≠ 0 := hT3.2.2.2.1.1.1 i
    have hxi : x i ≠ 0 := hsh.1.1 i
    set ζ := x2 i / x'' i ^ N1 with hζ
    have hζN : ζ ^ N2 = 1 := by
      rw [hζ, div_pow, hT2.2.2.1 i, ← pow_mul, hT3.2.2.1 i, div_self hxi]
    have hint : IsIntegral C ζ := IsIntegral.of_pow hT2.1 (by rw [hζN]; exact isIntegral_one)
    obtain ⟨c, hcζ⟩ := minpoly.mem_range_of_degree_eq_one C ζ
      (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint))
    have hx2eq : x2 i = algebraMap C Ω c * x'' i ^ N1 := by
      rw [hcζ, hζ, div_mul_cancel₀ _ (pow_ne_zero _ hx0)]
    rw [hx2eq]
    exact mul_mem (F3.algebraMap_mem c) (pow_mem (hx'' i) _)
  have hK : grothendieckGroup C x2 W θ2 ≤ F3 := by
    refine adjoin_le_iff.2 ?_
    rintro a ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ha)
    · exact hx2 i
    · exact h13 (hWF1 j)
    · rw [Set.mem_singleton_iff] at ha
      subst ha
      exact hRootTransfer (by simp)
  refine ⟨F3, ⟨N1 * N2, x'', θ'', hT3, hF3⟩, h13, fun a ha => ?_⟩
  have haH : a ∈ henselization w (grothendieckGroup C x2 W θ2) := by rw [← hF2]; exact ha
  have hsub : (grothendieckGroup C x2 W θ2 : Set Ω) ⊆ henselization w (grothendieckGroup C x'' W θ'') := by
    rw [← hF3]; exact fun b hb => hK hb
  have hfin := henselization_subset (grothendieckGroup C x'' W θ'') (grothendieckGroup C x2 W θ2) hsub haH
  rw [← hF3] at hfin
  exact hfin

theorem exists_root_of_integral (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hi : henselizationEquiv p w C) (hc : localUniformizationDatum p w C) : ResidueFieldCompatible p w C :=
  exists_root_of_isSimpleRoot p w C hi (isRoot_of_directLimit p w C hc) (isRoot_of_dvd p w C hc) (isRoot_residueField_of p w C hc)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
