import LargeCharacteristic.LimitLemma.RootSetting
import LargeCharacteristic.Foundations.ValuationExtension

noncomputable section

namespace LargeCharacteristic

open Polynomial

private theorem rootGaussValue_withTop_ext {x y : WithTop ℝ}
    (h : ∀ a : ℝ, (a : WithTop ℝ) ≤ x ↔ (a : WithTop ℝ) ≤ y) : x = y := by
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => rfl
    | coe y =>
      have := WithTop.coe_le_coe.1 ((h (y + 1)).1 le_top)
      exfalso; linarith
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top =>
      have := WithTop.coe_le_coe.1 ((h (x + 1)).2 le_top)
      exfalso; linarith
    | coe y =>
      have h1 := WithTop.coe_le_coe.1 ((h x).1 le_rfl)
      have h2 := WithTop.coe_le_coe.1 ((h y).2 le_rfl)
      exact congrArg _ (le_antisymm h1 h2)

private theorem rootGaussValue_eq_gaussValue {S : Type*} [CommRing S] (v : RealValuation S)
    (c : S) (R : ℝ) (g : S[X]) :
    rootGaussValue v c R g = gaussValue v R (g.comp (X + C c)) := by
  classical
  unfold rootGaussValue gaussValue
  apply le_antisymm
  · refine Finset.le_inf fun i _ => ?_
    by_cases hi : i ∈ (g.comp (X + C c)).support
    · exact Finset.inf_le hi
    · rw [Polynomial.notMem_support_iff.1 hi, AddValuation.map_zero, WithTop.top_add]
      exact le_top
  · refine Finset.le_inf fun i hi => ?_
    exact Finset.inf_le (Finset.mem_range.2
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)))

theorem rootGaussValue_prod_X_sub_C {F : Type*} [Field F] (v : RealValuation F) (c : F) (R : ℝ)
    {r : ℕ} (θ : Fin r → F) :
    rootGaussValue v c R (∏ a, (X - C (θ a))) = ∑ a, min (v (θ a - c)) ((R : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨vt, hvt⟩ := RealValuation.exists_gauss v R
  rw [rootGaussValue_eq_gaussValue, prod_comp, ← hvt]
  have hlin : ∀ a, (X - C (θ a)).comp (X + C c) = X - C (θ a - c) := by
    intro a
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  simp_rw [hlin]
  have hone : ∀ x : F, vt (X - C x) = min (v x) ((R : ℝ) : WithTop ℝ) := by
    intro x
    rw [hvt, gaussValue, natDegree_X_sub_C, show Finset.range (1 + 1) = insert 0 {1} by decide,
      Finset.inf_insert, Finset.inf_singleton]
    simp [coeff_X, coeff_C, AddValuation.map_neg]
  have hprod : ∀ s : Finset (Fin r),
      vt (∏ a ∈ s, (X - C (θ a - c))) = ∑ a ∈ s, vt (X - C (θ a - c)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih]
  rw [hprod]
  exact Finset.sum_congr rfl fun a _ => hone _

theorem rootGaussValue_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (v : RealValuation S) (w : RealValuation T) (hvw : ∀ s, w (f s) = v s) (c : S) (R : ℝ)
    (g : S[X]) : rootGaussValue w (f c) R (g.map f) = rootGaussValue v c R g := by
  apply rootGaussValue_withTop_ext
  intro a
  rw [le_rootGaussValue_iff, le_rootGaussValue_iff]
  have hcomp : (g.map f).comp (X + C (f c)) = (g.comp (X + C c)).map f := by
    rw [Polynomial.map_comp]
    simp
  simp only [hcomp, coeff_map, hvw]

theorem rootGaussValue_root_ge_of_coeff_ge {F : Type*} [Field F] (v : RealValuation F) (χ : F[X])
    (hχ : χ.Monic) (B : ℝ)
    (hB : ∀ i, 1 ≤ i → i ≤ χ.natDegree →
      (((i : ℝ) * B : ℝ) : WithTop ℝ) ≤ v (χ.coeff (χ.natDegree - i)))
    (θ : F) (hθ : χ.eval θ = 0) : (B : WithTop ℝ) ≤ v θ := by
  obtain ⟨w, hw⟩ := RealValuation.exists_extension (L := F) (E := AlgebraicClosure F) v
  have hs : (χ.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have hall := (weakNewton_roots_ge_iff v w hw hχ hs B).2 (by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [hχ.coeff_natDegree]
    · exact hB l hl0 hl)
  have hmem : algebraMap F (AlgebraicClosure F) θ ∈
      (χ.map (algebraMap F (AlgebraicClosure F))).roots := by
    rw [mem_roots (hχ.map _).ne_zero, IsRoot.def, eval_map, eval₂_at_apply, hθ, map_zero]
  have := hall _ hmem
  rwa [hw] at this

theorem rootGaussValue_exists_extension {A : Type*} [CommRing A] [IsDomain A] (v : RealValuation A)
    (hv : ∀ a, a ≠ 0 → v a ≠ ⊤) :
    ∃ w : RealValuation (RootClosure A), ∀ a, w (algebraMap A (RootClosure A) a) = v a := by
  classical
  have hS : nonZeroDivisors A ≤ (AddValuation.toValuation v).supp.primeCompl := by
    intro a ha
    change a ∉ AddValuation.supp v
    rw [AddValuation.mem_supp_iff]
    exact hv a (nonZeroDivisors.ne_zero ha)
  let w1 : RealValuation (FractionRing A) :=
    AddValuation.ofValuation ((AddValuation.toValuation v).extendToLocalization hS (FractionRing A))
  have hw1 : ∀ a, w1 (algebraMap A (FractionRing A) a) = v a := by
    intro a
    simp only [w1, AddValuation.ofValuation_apply, Valuation.extendToLocalization_apply_map_apply,
      AddValuation.toValuation_apply]
    rfl
  obtain ⟨w, hw⟩ := RealValuation.exists_extension (L := FractionRing A) (E := RootClosure A) w1
  refine ⟨w, fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply A (FractionRing A) (RootClosure A), hw, hw1]

private theorem rootGaussValue_sym_coeff {S' T : Type*} [CommRing S'] [CommRing T] {r : ℕ}
    (W' : S'[X]) (φ : S' →+* T) (θ : Fin r → T) (hθ : W'.map φ = ∏ a, (X - C (θ a)))
    (i : Fin r) :
    φ ((-1) ^ ((i : ℕ) + 1) * W'.coeff (r - ((i : ℕ) + 1))) =
      MvPolynomial.eval₂ φ θ (MvPolynomial.esymm (Fin r) S' ((i : ℕ) + 1)) := by
  let _ := φ.toAlgebra
  have hi : (i : ℕ) + 1 ≤ r := i.isLt
  have hcard : Multiset.card (Finset.univ.val.map θ) = r := by simp
  have hv := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map θ) (k := r - ((i : ℕ) + 1))
    (by rw [hcard]; omega)
  rw [hcard, Nat.sub_sub_self hi, Multiset.map_map] at hv
  have hprod : (∏ a, (X - C (θ a)) : T[X]) =
      (Finset.univ.val.map ((fun t => X - C t) ∘ θ)).prod := by
    rw [Finset.prod_eq_multiset_prod]
    rfl
  have h2 : MvPolynomial.eval₂ φ θ (MvPolynomial.esymm (Fin r) S' ((i : ℕ) + 1)) =
      (Finset.univ.val.map θ).esymm ((i : ℕ) + 1) := by
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin r) (R := S'), MvPolynomial.aeval_def]
    rfl
  rw [h2, map_mul, ← Polynomial.coeff_map, hθ, hprod, hv, map_pow, map_neg, map_one, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private theorem rootGaussValue_sym_eval {S' T : Type*} [CommRing S'] [CommRing T] {r : ℕ}
    (φ : S' →+* T) (θ : Fin r → T) (c : Fin r → S')
    (hc : ∀ i : Fin r,
      φ (c i) = MvPolynomial.eval₂ φ θ (MvPolynomial.esymm (Fin r) S' ((i : ℕ) + 1)))
    (P : MvPolynomial (Fin r) S') :
    φ (MvPolynomial.eval c P) = MvPolynomial.eval₂ φ θ
      (MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) S' ((i : ℕ) + 1)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, hp, hc i]

theorem rootGaussValue_exists_symmetric_lift {S' S F F' : Type*} [CommRing S'] [CommRing S]
    [Field F] [Field F'] [Algebra S F] [Algebra S' F'] (red : S' →+* S) {r : ℕ} (W' : S'[X])
    (hW' : W'.Monic) (hdeg : W'.natDegree = r) (θ : Fin r → F)
    (hθ : (W'.map red).map (algebraMap S F) = ∏ a, (X - C (θ a))) (θ' : Fin r → F')
    (hθ' : W'.map (algebraMap S' F') = ∏ a, (X - C (θ' a)))
    (Φ : MvPolynomial (Fin r) S') (hΦ : Φ.IsSymmetric) :
    ∃ s : S', algebraMap S F (red s) = MvPolynomial.aeval θ (Φ.map red) ∧
      algebraMap S' F' s = MvPolynomial.aeval θ' Φ := by
  classical
  obtain ⟨P, hP⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin r) (n := r) S' (by simp)
    ⟨Φ, (MvPolynomial.mem_symmetricSubalgebra _).2 hΦ⟩
  have hPΦ : MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) S' ((i : ℕ) + 1)) P
      = Φ := (MvPolynomial.esymmAlgHom_apply P).symm.trans (congrArg Subtype.val hP)
  let c : Fin r → S' := fun i => (-1) ^ ((i : ℕ) + 1) * W'.coeff (r - ((i : ℕ) + 1))
  refine ⟨MvPolynomial.eval c P, ?_, ?_⟩
  · have hθ2 : W'.map ((algebraMap S F).comp red) = ∏ a, (X - C (θ a)) := by
      rw [← Polynomial.map_map]
      exact hθ
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← hPΦ, ← RingHom.comp_apply]
    exact rootGaussValue_sym_eval _ θ c (rootGaussValue_sym_coeff W' _ θ hθ2) P
  · rw [MvPolynomial.aeval_def, ← hPΦ]
    exact rootGaussValue_sym_eval _ θ' c (rootGaussValue_sym_coeff W' _ θ' hθ') P

end LargeCharacteristic
