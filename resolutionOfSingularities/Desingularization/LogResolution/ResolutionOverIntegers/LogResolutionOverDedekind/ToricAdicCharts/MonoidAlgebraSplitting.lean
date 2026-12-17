import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.VariableSplitting

section
variable (k : Type u) [CommRing k] {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
  (hQ : IsProdNatOrthant Q Q₁) (c : ℕ)

theorem toricMonomial_zero {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : toricMonomial k Q c 0 = 1 := by
  show C (AddMonoidAlgebra.single 0 1) = 1
  rw [← AddMonoidAlgebra.one_def, map_one]

theorem toricMonomial_add {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (a b : Q) :
    toricMonomial k Q c (a + b) = toricMonomial k Q c a * toricMonomial k Q c b := by
  simp [toricMonomial, ← map_mul, AddMonoidAlgebra.single_mul_single]

variable {k c}

def inl (q : Q₁) : Q := ⟨Fin.append q.1 0, by
  rw [hQ]; refine ⟨by simpa using q.2, fun j => by simp⟩⟩

def unitVector (j : Fin b) : Q := ⟨Fin.append 0 (Pi.single j 1), by
  rw [hQ]; refine ⟨by simp only [Fin.append_left]; exact Q₁.zero_mem, fun j' => ?_⟩
  simp only [Fin.append_right]; by_cases h : j' = j
  · subst h; simp
  · simp [h]⟩

def fst (q : Q) : Q₁ := ⟨fun i => q.1 (Fin.castAdd b i), ((hQ q.1).1 q.2).1⟩

theorem inl_add (x y : Q₁) : inl hQ (x + y) = inl hQ x + inl hQ y := by
  apply Subtype.ext; funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [inl]

theorem fst_add (x y : Q) : fst hQ (x + y) = fst hQ x + fst hQ y := by
  apply Subtype.ext; funext i; simp [fst]

theorem fst_inl (x : Q₁) : fst hQ (inl hQ x) = x := by
  apply Subtype.ext; funext i; simp [fst, inl]

theorem apply_natAdd_nonneg (hQ : IsProdNatOrthant Q Q₁) (q : Q) (j : Fin b) : 0 ≤ q.1 (Fin.natAdd r₁ j) := ((hQ q.1).1 q.2).2 j

end
section
variable {k : Type u} [CommRing k] {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
  (hQ : IsProdNatOrthant Q Q₁) (c : ℕ)

theorem inl_zero : inl hQ (0 : Q₁) = 0 := by
  apply Subtype.ext; funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [inl]

noncomputable def mergeMonoidHom : Multiplicative Q₁ →* ToricPolynomialRing k Q c where
  toFun x := toricMonomial k Q c (inl hQ x.toAdd)
  map_one' := by rw [toAdd_one, inl_zero]; exact toricMonomial_zero k c Q
  map_mul' x y := by rw [toAdd_mul, inl_add, toricMonomial_add]

noncomputable def mergeHom : ToricPolynomialRing k Q₁ (c + b) →+* ToricPolynomialRing k Q c :=
  eval₂Hom (AddMonoidAlgebra.lift k (ToricPolynomialRing k Q c) Q₁ (mergeMonoidHom hQ c)).toRingHom
    (Fin.append (fun i => X i) (fun j => toricMonomial k Q c (unitVector hQ j)))

noncomputable def splitMonoidHom : Multiplicative Q →* ToricPolynomialRing k Q₁ (c + b) where
  toFun x := C (AddMonoidAlgebra.single (fst hQ x.toAdd) 1) *
    ∏ j : Fin b, X (Fin.natAdd c j) ^ (x.toAdd.1 (Fin.natAdd r₁ j)).toNat
  map_one' := by
    have : fst hQ (0 : Q) = 0 := Subtype.ext (by funext i; simp [fst])
    simp [this, ← AddMonoidAlgebra.one_def]
  map_mul' x y := by
    rw [toAdd_mul, fst_add, ← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul]
    have h : ∀ j : Fin b, ((x.toAdd + y.toAdd).1 (Fin.natAdd r₁ j)).toNat =
        (x.toAdd.1 (Fin.natAdd r₁ j)).toNat + (y.toAdd.1 (Fin.natAdd r₁ j)).toNat := fun j => by
      rw [AddMemClass.coe_add, Pi.add_apply, Int.toNat_add (apply_natAdd_nonneg hQ _ j) (apply_natAdd_nonneg hQ _ j)]
    simp only [h, pow_add, Finset.prod_mul_distrib]
    ring

noncomputable def splitHom : ToricPolynomialRing k Q c →+* ToricPolynomialRing k Q₁ (c + b) :=
  eval₂Hom (AddMonoidAlgebra.lift k (ToricPolynomialRing k Q₁ (c + b)) Q (splitMonoidHom hQ c)).toRingHom (fun i => X (Fin.castAdd b i))

theorem mergeHom_C_single (q : Q₁) (a : k) :
    mergeHom hQ c (C (AddMonoidAlgebra.single q a)) = a • toricMonomial k Q c (inl hQ q) := by
  simp [mergeHom, mergeMonoidHom]

theorem splitHom_C_single (q : Q) (a : k) :
    splitHom hQ c (C (AddMonoidAlgebra.single q a)) = a • (C (AddMonoidAlgebra.single (fst hQ q) 1) *
      ∏ j : Fin b, X (Fin.natAdd c j) ^ (q.1 (Fin.natAdd r₁ j)).toNat) := by
  simp [splitHom, splitMonoidHom]

end

section
variable {k : Type u} [CommRing k] {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
  (hQ : IsProdNatOrthant Q Q₁) (c : ℕ)

theorem toricMonomial_nsmul {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (u : Q) (n : ℕ) :
    toricMonomial k Q c (n • u) = toricMonomial k Q c u ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact toricMonomial_zero k c Q
  | succ n ih => rw [succ_nsmul, toricMonomial_add, ih, pow_succ]

theorem toricMonomial_sum {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) {ι : Type} (s : Finset ι) (n : ι → ℕ) (u : ι → Q) :
    toricMonomial k Q c (∑ i ∈ s, n i • u i) = ∏ i ∈ s, toricMonomial k Q c (u i) ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact toricMonomial_zero k c Q
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, toricMonomial_add, toricMonomial_nsmul, ih]

theorem eq_inl_fst_add_sum_unitVector (q : Q) :
    q = inl hQ (fst hQ q) + ∑ j : Fin b, (q.1 (Fin.natAdd r₁ j)).toNat • unitVector hQ j := by
  apply Subtype.ext; funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [inl, fst, unitVector, Finset.sum_apply]
  · simp [inl, fst, unitVector, Finset.sum_apply, Pi.single_apply]
    exact apply_natAdd_nonneg hQ q j

theorem C_single_zero {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (n : ℕ) (a : k) :
    (C (AddMonoidAlgebra.single 0 a) : ToricPolynomialRing k Q n) = algebraMap k (ToricPolynomialRing k Q n) a := by
  rw [MvPolynomial.algebraMap_apply]; rfl

theorem mergeHom_algebraMap (a : k) : mergeHom (k := k) hQ c (algebraMap k _ a) = algebraMap k _ a := by
  rw [MvPolynomial.algebraMap_apply, mergeHom, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem splitHom_algebraMap (a : k) : splitHom (k := k) hQ c (algebraMap k _ a) = algebraMap k _ a := by
  rw [MvPolynomial.algebraMap_apply, splitHom, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem mergeHom_X_natAdd (j : Fin b) : mergeHom (k := k) hQ c (X (Fin.natAdd c j)) = toricMonomial k Q c (unitVector hQ j) := by
  rw [mergeHom, eval₂Hom_X', Fin.append_right]

theorem mergeHom_X_castAdd (i : Fin c) : mergeHom (k := k) hQ c (X (Fin.castAdd b i)) = X i := by
  rw [mergeHom, eval₂Hom_X', Fin.append_left]

theorem mergeHom_toricMonomial (q : Q₁) : mergeHom (k := k) hQ c (toricMonomial k Q₁ (c + b) q) = toricMonomial k Q c (inl hQ q) := by
  rw [toricMonomial, mergeHom_C_single, one_smul]

theorem mergeHom_comp_splitHom : (mergeHom (k := k) hQ c).comp (splitHom hQ c) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro x
    have h : ((mergeHom (k := k) hQ c).comp (splitHom hQ c)).comp C = C := by
      apply AddMonoidAlgebra.ringHom_ext
      · intro a
        show mergeHom hQ c (splitHom hQ c (C (AddMonoidAlgebra.single 0 a))) = C (AddMonoidAlgebra.single 0 a)
        rw [C_single_zero, splitHom_algebraMap, mergeHom_algebraMap]
      · intro q
        show mergeHom hQ c (splitHom hQ c (C (AddMonoidAlgebra.single q 1))) = C (AddMonoidAlgebra.single q 1)
        rw [splitHom_C_single, one_smul, map_mul, map_prod]
        simp only [map_pow, mergeHom_X_natAdd]
        rw [show (C (AddMonoidAlgebra.single (fst hQ q) 1) : ToricPolynomialRing k Q₁ (c + b)) = toricMonomial k Q₁ (c + b) (fst hQ q)
          from rfl, mergeHom_toricMonomial, ← toricMonomial_sum, ← toricMonomial_add, ← eq_inl_fst_add_sum_unitVector]
        rfl
    exact RingHom.congr_fun h x
  · intro i
    show mergeHom hQ c (splitHom hQ c (X i)) = X i
    rw [splitHom, eval₂Hom_X', mergeHom_X_castAdd]

theorem splitHom_comp_mergeHom : (splitHom (k := k) hQ c).comp (mergeHom hQ c) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro x
    have h : ((splitHom (k := k) hQ c).comp (mergeHom hQ c)).comp C = C := by
      apply AddMonoidAlgebra.ringHom_ext
      · intro a
        show splitHom hQ c (mergeHom hQ c (C (AddMonoidAlgebra.single 0 a))) = C (AddMonoidAlgebra.single 0 a)
        rw [C_single_zero, mergeHom_algebraMap, splitHom_algebraMap]
      · intro q
        show splitHom hQ c (mergeHom hQ c (C (AddMonoidAlgebra.single q 1))) = C (AddMonoidAlgebra.single q 1)
        rw [mergeHom_C_single, one_smul, toricMonomial, splitHom_C_single, one_smul, fst_inl]
        simp [inl]
    exact RingHom.congr_fun h x
  · intro i
    show splitHom hQ c (mergeHom hQ c (X i)) = X i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [mergeHom_X_castAdd, splitHom, eval₂Hom_X']
    · rw [mergeHom_X_natAdd, toricMonomial, splitHom_C_single, one_smul]
      have h0 : fst hQ (unitVector hQ j) = 0 := Subtype.ext (by funext i; simp [fst, unitVector])
      rw [h0]
      simp only [unitVector, Fin.append_right]
      rw [Finset.prod_eq_single j (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ j) h)]
      simp [← AddMonoidAlgebra.one_def]

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.VariableSplitting
