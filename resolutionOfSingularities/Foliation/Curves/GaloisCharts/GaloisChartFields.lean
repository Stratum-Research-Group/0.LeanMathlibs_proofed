import Foliation.Curves.GaloisCharts.ChartAssembly
import Foliation.Algebra.DerivationAlgebraicExtension

open AlgebraicGeometry CategoryTheory Polynomial

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

section Galois
variable (K : Type u) [Field K]

noncomputable def galoisChartPoly (m : ℕ) (G : K) : K[X] := (X ^ m - C G) * cyclotomic m K

variable [CharZero K]

instance isGalois_galoisChartPoly (m : ℕ) (G : K) : IsGalois K (galoisChartPoly K m G).SplittingField := ⟨⟩

theorem exists_galoisChart (m : ℕ) (hm : 0 < m) (G : K) (hG : G ≠ 0) :
    ∃ g ζ : (galoisChartPoly K m G).SplittingField, g ^ m = algebraMap K _ G ∧ IsPrimitiveRoot ζ m ∧
      IntermediateField.adjoin K {g, ζ} = ⊤ := by
  have : NeZero m := ⟨hm.ne'⟩
  set L := (galoisChartPoly K m G).SplittingField
  have hs : Splits ((galoisChartPoly K m G).map (algebraMap K L)) := SplittingField.splits _
  have h1ne : X ^ m - C G ≠ (0 : K[X]) := X_pow_sub_C_ne_zero hm G
  have h2ne : cyclotomic m K ≠ 0 := cyclotomic_ne_zero m K
  have hpne : (galoisChartPoly K m G).map (algebraMap K L) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero h1ne h2ne)
  have hs1 : Splits ((X ^ m - C G).map (algebraMap K L)) :=
    hs.of_dvd hpne (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hs2 : Splits ((cyclotomic m K).map (algebraMap K L)) :=
    hs.of_dvd hpne (Polynomial.map_dvd _ (dvd_mul_left _ _))
  obtain ⟨g, hg⟩ := hs1.exists_eval_eq_zero (by
    rw [degree_map, degree_X_pow_sub_C hm]; exact_mod_cast hm.ne')
  obtain ⟨ζ, hζ⟩ := hs2.exists_eval_eq_zero (by
    rw [degree_map, degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hm).ne')
  have hgm : g ^ m = algebraMap K L G := by
    simpa [sub_eq_zero] using hg
  have hζp : IsPrimitiveRoot ζ m := by
    rw [map_cyclotomic] at hζ
    exact (isRoot_cyclotomic_iff).1 hζ
  refine ⟨g, ζ, hgm, hζp, ?_⟩
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at hgm
    exact hG ((algebraMap K L).injective (by rw [← hgm, _root_.map_zero]))
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin K ((galoisChartPoly K m G).rootSet L) := by
    rw [SplittingField.adjoin_rootSet]; trivial
  have hgmem : g ∈ IntermediateField.adjoin K {g, ζ} := IntermediateField.subset_adjoin K _ (by simp)
  have hζmem : ζ ∈ IntermediateField.adjoin K {g, ζ} := IntermediateField.subset_adjoin K _ (by simp)
  have hle : Algebra.adjoin K ((galoisChartPoly K m G).rootSet L) ≤
      (IntermediateField.adjoin K {g, ζ}).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [mem_rootSet'] at hy
    obtain ⟨-, hy⟩ := hy
    simp only [galoisChartPoly, _root_.map_mul, mul_eq_zero] at hy
    rcases hy with hy | hy
    · have hym : y ^ m = algebraMap K L G := by simpa [sub_eq_zero] using hy
      have h1 : (y / g) ^ m = 1 := by
        rw [div_pow, hym, ← hgm, div_self (pow_ne_zero _ hg0)]
      obtain ⟨i, -, hi⟩ := hζp.eq_pow_of_pow_eq_one h1
      have : y = g * ζ ^ i := by rw [hi, mul_comm]; exact (div_mul_cancel₀ y hg0).symm
      rw [this]; exact mul_mem hgmem (pow_mem hζmem i)
    · have hyp : IsPrimitiveRoot y m := by
        rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic] at hy
        exact isRoot_cyclotomic_iff.1 hy
      obtain ⟨i, -, hi⟩ := hζp.eq_pow_of_pow_eq_one hyp.pow_eq_one
      rw [← hi]; exact pow_mem hζmem i
  exact hle hx

end Galois

section Gal
variable (k K L : Type u) [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def relativeGaloisGroup : Subgroup (L ≃ₐ[k] L) where
  carrier := {σ | ∀ a : K, σ (algebraMap K L a) = algebraMap K L a}
  mul_mem' := by
    intro σ τ hσ hτ a
    rw [AlgEquiv.mul_apply, hτ a, hσ a]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro σ hσ a
    rw [AlgEquiv.aut_inv]
    exact (σ.symm_apply_eq).2 (hσ a).symm

def toAlgEquivOver (σ : relativeGaloisGroup k K L) : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := σ.1.toRingEquiv) σ.2

theorem toAlgEquivOver_restrictScalars (σ : relativeGaloisGroup k K L) : (toAlgEquivOver k K L σ).restrictScalars k = σ.1 :=
  AlgEquiv.ext fun _ => rfl

theorem restrictScalars_mem_relativeGaloisGroup (σ : L ≃ₐ[K] L) : σ.restrictScalars k ∈ relativeGaloisGroup k K L := fun a => σ.commutes a

theorem finite_relativeGaloisGroup [FiniteDimensional K L] : Finite (relativeGaloisGroup k K L) :=
  Finite.of_injective (toAlgEquivOver k K L) (fun σ τ h => Subtype.ext (AlgEquiv.ext fun x => by
    have := congrArg (fun e : L ≃ₐ[K] L => e x) h
    exact this))

theorem forall_relativeGaloisGroup_map_eq {S : Subalgebra k L}
    (hS : ∀ σ : L ≃ₐ[K] L, S.map (σ.restrictScalars k).toAlgHom = S) :
    ∀ σ ∈ relativeGaloisGroup k K L, S.map σ.toAlgHom = S := by
  intro σ hσ
  have := hS (toAlgEquivOver k K L ⟨σ, hσ⟩)
  rwa [toAlgEquivOver_restrictScalars] at this

theorem forall_algEquiv_map_eq {S : Subalgebra k L} (hS : ∀ σ ∈ relativeGaloisGroup k K L, S.map σ.toAlgHom = S) :
    ∀ σ : L ≃ₐ[K] L, S.map (σ.restrictScalars k).toAlgHom = S :=
  fun σ => hS _ (restrictScalars_mem_relativeGaloisGroup k K L σ)

end Gal

section Val
variable {K : Type u} [Field K]

def nonnegValuationSubring (μ : AddValuation K (WithTop ℤ)) : ValuationSubring K where
  carrier := {x | 0 ≤ μ x}
  mul_mem' := by
    intro a b ha hb
    change 0 ≤ μ (a * b)
    rw [AddValuation.map_mul]; exact add_nonneg ha hb
  one_mem' := by change 0 ≤ μ 1; rw [AddValuation.map_one]
  add_mem' := by
    intro a b ha hb
    exact le_trans (le_min ha hb) (AddValuation.map_add μ a b)
  zero_mem' := by change 0 ≤ μ 0; rw [AddValuation.map_zero]; exact le_top
  neg_mem' := by
    intro x hx
    change 0 ≤ μ (-x); rw [AddValuation.map_neg]; exact hx
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x = 0
    · left; change 0 ≤ μ x; rw [hx, AddValuation.map_zero]; exact le_top
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff μ).2 hx)
      change 0 ≤ μ x ∨ 0 ≤ μ x⁻¹
      rw [AddValuation.map_inv, ← hn]
      rcases le_total 0 n with h | h
      · left; exact_mod_cast h
      · right; rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]; exact_mod_cast (neg_nonneg.2 h)

theorem mem_nonnegValuationSubring (μ : AddValuation K (WithTop ℤ)) (x : K) : x ∈ nonnegValuationSubring μ ↔ 0 ≤ μ x := Iff.rfl

theorem isNonunitIn_nonnegValuationSubring_iff (μ : AddValuation K (WithTop ℤ)) (z : K) :
    IsNonunitIn (nonnegValuationSubring μ : Set K) z ↔ 0 < μ z := by
  unfold IsNonunitIn
  by_cases hz : z = 0
  · subst hz; simp [AddValuation.map_zero]
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff μ).2 hz)
    simp only [hz, false_or, SetLike.mem_coe, mem_nonnegValuationSubring, AddValuation.map_inv, ← hn]
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
    constructor
    · intro h; push Not at h; exact_mod_cast (neg_neg_iff_pos.1 (by exact_mod_cast h))
    · intro h h2; have h1 : (0 : ℤ) < n := by exact_mod_cast h
      have h3 : (0 : ℤ) ≤ -n := by exact_mod_cast h2
      omega

theorem ringDominates_nonnegValuationSubring (μ : AddValuation K (WithTop ℤ)) {R : Set K} (h : ValuationDominates μ R) :
    RingDominates R (nonnegValuationSubring μ : Set K) :=
  ⟨fun x hx => (h x hx).1, fun z hz => (h z hz).2.symm.trans (isNonunitIn_nonnegValuationSubring_iff μ z).symm⟩

theorem isValuationRingOver_nonnegValuationSubring (k : Type u) [Field k] [Algebra k K] (μ : AddValuation K (WithTop ℤ))
    (hμ : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) : IsValuationRingOver k (nonnegValuationSubring μ) := by
  intro c
  by_cases hc : c = 0
  · subst hc; rw [_root_.map_zero]; exact (nonnegValuationSubring μ).zero_mem
  · change 0 ≤ μ _; rw [hμ c hc]

variable (k : Type u) [Field k] [Algebra k K] {L : Type u} [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem mem_comapBaseField (O : Subalgebra k L) (x : K) : x ∈ comapBaseField k K O ↔ algebraMap K L x ∈ O := Iff.rfl

theorem isNonunitIn_comapBaseField_iff (O : Subalgebra k L) (x : K) :
    IsNonunitIn (comapBaseField k K O : Set K) x ↔ IsNonunitIn (O : Set L) (algebraMap K L x) := by
  unfold IsNonunitIn
  simp only [SetLike.mem_coe, mem_comapBaseField, map_inv₀, _root_.map_eq_zero_iff _ (algebraMap K L).injective]

theorem valuationDominates_comapBaseField (μ : AddValuation L (WithTop ℤ)) (O : Subalgebra k L)
    (h : ValuationDominates μ (O : Set L)) :
    ValuationDominates (μ.comap (algebraMap K L)) (comapBaseField k K O : Set K) := by
  intro x hx
  have := h _ hx
  exact ⟨this.1, this.2.trans (isNonunitIn_comapBaseField_iff k O x).symm⟩

end Val

end Foliation.Curves.GaloisCharts
