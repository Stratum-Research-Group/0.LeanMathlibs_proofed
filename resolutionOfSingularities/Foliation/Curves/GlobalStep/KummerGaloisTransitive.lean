import Mathlib

namespace Foliation.Curves.GlobalStep
open Polynomial

universe u

section Galois
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem isGalois_finiteDimensional_adjoin_primitiveRoot_radicals [CharZero K] {r' m : ℕ} (hm : 0 < m) (G : Fin r' → K) (n : Fin r' → L) (ζ : L)
    (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (hζ : IsPrimitiveRoot ζ m)
    (hadj : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤) :
    IsGalois K L ∧ FiniteDimensional K L := by
  let f : K[X] := (X ^ m - C 1) * ∏ i, (X ^ m - C (G i))
  have hfm : f.Monic :=
    (monic_X_pow_sub_C 1 hm.ne').mul (monic_prod_of_monic _ _ fun i _ => monic_X_pow_sub_C _ hm.ne')
  have hspl : (f.map (algebraMap K L)).Splits := by
    simp only [f, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      _root_.map_one]
    refine Splits.mul ?_ (Splits.prod fun i _ => X_pow_sub_C_splits_of_isPrimitiveRoot hζ (hn i))
    have h1 : (X ^ m - C (1 : L)).Splits := X_pow_sub_C_splits_of_isPrimitiveRoot hζ hζ.pow_eq_one
    simpa using h1
  have hroot : insert ζ (Set.range n) ⊆ (f.rootSet L : Set L) := by
    intro x hx
    rw [Polynomial.mem_rootSet]
    refine ⟨hfm.ne_zero, ?_⟩
    rcases hx with rfl | ⟨i, rfl⟩
    · simp [f, hζ.pow_eq_one]
    · simp only [f, _root_.map_mul, _root_.map_prod, _root_.map_sub, _root_.map_pow, aeval_X, aeval_C, _root_.map_one]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [hn i]; simp
  have hsf : IsSplittingField K L f := by
    rw [isSplittingField_iff_intermediateField]
    refine ⟨hspl, eq_top_iff.2 ?_⟩
    rw [← hadj]
    exact IntermediateField.adjoin.mono K _ _ hroot
  have := hsf
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  have : Normal K L := Normal.of_isSplittingField f
  have : PerfectField K := PerfectField.ofCharZero
  exact ⟨IsGalois.mk, inferInstance⟩

end Galois

section Trans
variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def integralClosureSet (y : Subalgebra k K) : Set L :=
  {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0}

theorem algEquiv_mem_integralClosureSet (y : Subalgebra k K) (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ integralClosureSet (L := L) y) :
    σ x ∈ integralClosureSet (L := L) y := by
  obtain ⟨p, hp, hc, he⟩ := hx
  refine ⟨p, hp, hc, ?_⟩
  rw [← Polynomial.aeval_def] at he ⊢
  have := Polynomial.aeval_algHom_apply σ.toAlgHom x p
  rw [show σ x = σ.toAlgHom x from rfl, this, he, _root_.map_zero]

theorem algebraMap_mem_integralClosureSet (y : Subalgebra k K) (a : y) : algebraMap K L (a : K) ∈ integralClosureSet (L := L) y :=
  ⟨(X - C a : Polynomial y).map (algebraMap y K), (monic_X_sub_C a).map _,
    fun j => by rw [coeff_map]; exact ((X - C a : Polynomial y).coeff j).2, by simp⟩

theorem mem_integralClosureSet_of_pow_eq_one {m : ℕ} (hm : 0 < m) (y : Subalgebra k K) {x : L} (hx : x ^ m = 1) :
    x ∈ integralClosureSet (L := L) y :=
  ⟨(X ^ m - C 1 : Polynomial y).map (algebraMap y K), (monic_X_pow_sub_C 1 hm.ne').map _,
    fun j => by rw [coeff_map]; exact ((X ^ m - C 1 : Polynomial y).coeff j).2, by simp [hx]⟩

variable (y : Subalgebra k K) (Ot : Subalgebra k L) (hOt : (Ot : Set L) = integralClosureSet (L := L) y)
include hOt

theorem mem_integralClosureSubalgebra_iff {x : L} : x ∈ Ot ↔ x ∈ integralClosureSet (L := L) y := by
  rw [← SetLike.mem_coe, hOt]

def baseToIntegralClosure : y →+* Ot where
  toFun a := ⟨algebraMap K L (a : K), (mem_integralClosureSubalgebra_iff y Ot hOt).2 (algebraMap_mem_integralClosureSet y a)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

abbrev galoisActionOnIntegralClosure : MulSemiringAction (L ≃ₐ[K] L) Ot where
  smul σ x := ⟨σ x, (mem_integralClosureSubalgebra_iff y Ot hOt).2 (algEquiv_mem_integralClosureSet y σ ((mem_integralClosureSubalgebra_iff y Ot hOt).1 x.2))⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero σ := Subtype.ext (_root_.map_zero σ)
  smul_add σ _ _ := Subtype.ext (_root_.map_add σ _ _)
  smul_one σ := Subtype.ext (_root_.map_one σ)
  smul_mul σ _ _ := Subtype.ext (_root_.map_mul σ _ _)

theorem exists_galois_conj_maximalIdeal_integralClosure [IsGalois K L] [FiniteDimensional K L] [IsLocalRing y]
    (hint : ∀ c : K, IsIntegral y c → c ∈ y) (M M' : Ideal Ot) [M.IsMaximal] [M'.IsMaximal] :
    ∃ σ : L ≃ₐ[K] L, ∀ (x : L) (hx : x ∈ Ot) (hx' : σ.symm x ∈ Ot),
      ((⟨x, hx⟩ : Ot) ∈ M' ↔ (⟨σ.symm x, hx'⟩ : Ot) ∈ M) := by
  let _ : Algebra y Ot := (baseToIntegralClosure y Ot hOt).toAlgebra
  let _ := galoisActionOnIntegralClosure y Ot hOt
  have hsc : SMulCommClass (L ≃ₐ[K] L) y Ot := ⟨fun σ a b => by
    apply Subtype.ext
    show σ ((algebraMap K L (a : K)) * (b : L)) = algebraMap K L (a : K) * σ (b : L)
    rw [_root_.map_mul, σ.commutes]⟩
  have hinv : Algebra.IsInvariant y Ot (L ≃ₐ[K] L) := ⟨fun b hb => by
    have hfix : ∀ σ : L ≃ₐ[K] L, σ (b : L) = b := fun σ => congrArg Subtype.val (hb σ)
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (b : L)).2 hfix
    obtain ⟨p, hp, hcoef, he⟩ := (mem_integralClosureSubalgebra_iff y Ot hOt).1 b.2
    rw [← hc, Polynomial.eval₂_at_apply, _root_.map_eq_zero_iff _ (algebraMap K L).injective] at he
    have hl : p ∈ Polynomial.lifts (algebraMap y K) :=
      (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hcoef j⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
    have hci : IsIntegral y c := ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact he⟩
    refine ⟨⟨c, hint c hci⟩, Subtype.ext ?_⟩
    show algebraMap K L c = b
    exact hc⟩
  have hint' : Algebra.IsIntegral y Ot := Algebra.IsInvariant.isIntegral y Ot (L ≃ₐ[K] L)
  have hu : M.under y = M'.under y := by
    have h1 : (M.under y).IsMaximal := Ideal.IsMaximal.under y M
    have h2 : (M'.under y).IsMaximal := Ideal.IsMaximal.under y M'
    rw [IsLocalRing.eq_maximalIdeal h1, IsLocalRing.eq_maximalIdeal h2]
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq y Ot (L ≃ₐ[K] L) M M' hu
  refine ⟨σ, fun x hx hx' => ?_⟩
  rw [hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

end Trans

end Foliation.Curves.GlobalStep
