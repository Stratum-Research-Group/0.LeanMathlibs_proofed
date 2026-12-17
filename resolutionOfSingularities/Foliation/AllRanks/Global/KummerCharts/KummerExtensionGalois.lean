import Foliation.AllRanks.Global.KummerCharts.KummerChartBasic

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section K1

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_algebraMap_eq_of_pow_eq_one [IsAlgClosed k] {m : ℕ} (hm : 0 < m) {z : E} (hz : z ^ m = 1) :
    ∃ c : k, algebraMap k E c = z := by
  have hi : IsIntegral k z := ⟨X ^ m - C 1, monic_X_pow_sub_C 1 hm.ne', by simp [hz]⟩
  have h : (minpoly k z).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible (k := k) (minpoly.irreducible hi)
  have hq : (minpoly k z).leadingCoeff = 1 := minpoly.monic hi
  have : aeval z (minpoly k z) = 0 := minpoly.aeval k z
  rw [eq_X_add_C_of_degree_eq_one h, hq, C_1, one_mul, aeval_add, aeval_X, aeval_C,
    add_eq_zero_iff_eq_neg] at this
  exact ⟨-(minpoly k z).coeff 0, by rw [_root_.map_neg]; exact this.symm⟩

theorem mem_intermediateField_of_pow_eq_one [IsAlgClosed k] (K : IntermediateField k E) {m : ℕ} (hm : 0 < m) {z : E}
    (hz : z ^ m = 1) : z ∈ K := by
  obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_pow_eq_one (k := k) hm hz
  exact K.algebraMap_mem c

noncomputable def kummerPolynomial (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) : K[X] :=
  (∏ i, (X ^ m - C (⟨G i, hG i⟩ : K))) * ∏ a, (X ^ e a - C (⟨h a, hh a⟩ : K))

theorem kummerPolynomial_ne_zero (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) (hm : 0 < m) (he : ∀ a, 0 < e a) :
    kummerPolynomial K G m h e hG hh ≠ 0 := by
  unfold kummerPolynomial
  refine mul_ne_zero ?_ ?_
  · exact Finset.prod_ne_zero_iff.2 fun i _ => (monic_X_pow_sub_C _ hm.ne').ne_zero
  · exact Finset.prod_ne_zero_iff.2 fun a _ => (monic_X_pow_sub_C _ (he a).ne').ne_zero

theorem kummerRoots_eq_rootSet_kummerPolynomial (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) (hm : 0 < m) (he : ∀ a, 0 < e a) :
    kummerRoots G m h e = ((kummerPolynomial K G m h e hG hh).rootSet E : Set E) := by
  letI : Algebra K E := K.toAlgebra
  letI : Module.IsTorsionFree K E := DivisionSemiring.to_moduleIsTorsionFree
  ext x
  rw [mem_rootSet_of_ne (kummerPolynomial_ne_zero K G m h e hG hh hm he)]
  simp only [kummerPolynomial, _root_.map_mul, _root_.map_prod, _root_.map_sub, _root_.map_pow, aeval_X, aeval_C, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, kummerRoots, Set.mem_union, Set.mem_setOf_eq]
  rfl

theorem kummerExtension_eq_adjoin_rootSet (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) (hm : 0 < m) (he : ∀ a, 0 < e a) :
    kummerExtension K G m h e = IntermediateField.adjoin K ((kummerPolynomial K G m h e hG hh).rootSet E) := by
  unfold kummerExtension
  rw [kummerRoots_eq_rootSet_kummerPolynomial K G m h e hG hh hm he]

theorem kummerExtension_isSplittingField [IsAlgClosed E] (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) (hm : 0 < m) (he : ∀ a, 0 < e a) :
    IsSplittingField K (kummerExtension K G m h e) (kummerPolynomial K G m h e hG hh) := by
  rw [kummerExtension_eq_adjoin_rootSet K G m h e hG hh hm he]
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

theorem kummerExtension_finiteDimensional [IsAlgClosed E] (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) (hm : 0 < m) (he : ∀ a, 0 < e a) :
    FiniteDimensional K (kummerExtension K G m h e) := by
  haveI := kummerExtension_isSplittingField K G m h e hG hh hm he
  exact IsSplittingField.finiteDimensional _ (kummerPolynomial K G m h e hG hh)

theorem kummerExtension_isGalois [IsAlgClosed E] [CharZero k] (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) (hm : 0 < m)
    (he : ∀ a, 0 < e a) : IsGalois K (kummerExtension K G m h e) := by
  haveI := kummerExtension_isSplittingField K G m h e hG hh hm he
  haveI := kummerExtension_finiteDimensional K G m h e hG hh hm he
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Normal K (kummerExtension K G m h e) := Normal.of_isSplittingField (kummerPolynomial K G m h e hG hh)
  haveI : Algebra.IsAlgebraic K (kummerExtension K G m h e) := Algebra.IsAlgebraic.of_finite _ _
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

theorem kummerAct_eq_of_mem {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {x : E} (hx : x ∈ kummerExtension K G m h e) :
    kummerAct σ x = ((σ ⟨x, hx⟩ : kummerExtension K G m h e) : E) := by
  unfold kummerAct; rw [dif_pos hx]

theorem kummerAct_coe {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) (x : kummerExtension K G m h e) :
    kummerAct σ (x : E) = ((σ x : kummerExtension K G m h e) : E) := by
  rw [kummerAct_eq_of_mem σ x.2]

theorem kummerAct_mem_kummerExtension {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {x : E} (hx : x ∈ kummerExtension K G m h e) :
    kummerAct σ x ∈ kummerExtension K G m h e := by
  rw [kummerAct_eq_of_mem σ hx]; exact (σ ⟨x, hx⟩).2

theorem kummerAct_mul {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ τ : KummerGroup K G m h e) {x : E} (hx : x ∈ kummerExtension K G m h e) :
    kummerAct (σ * τ) x = kummerAct σ (kummerAct τ x) := by
  rw [kummerAct_eq_of_mem _ hx, kummerAct_eq_of_mem τ hx, kummerAct_coe]
  rfl

theorem kummerAct_one {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (x : E) : kummerAct (1 : KummerGroup K G m h e) x = x := by
  unfold kummerAct; split_ifs <;> rfl

theorem kummerAct_of_mem_base {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {c : E} (hc : c ∈ K) : kummerAct σ c = c := by
  have hc' : c ∈ kummerExtension K G m h e := (kummerExtension K G m h e).algebraMap_mem ⟨c, hc⟩
  rw [kummerAct_eq_of_mem σ hc']
  have : (⟨c, hc'⟩ : kummerExtension K G m h e) = algebraMap K (kummerExtension K G m h e) ⟨c, hc⟩ := rfl
  rw [this, σ.commutes]; rfl

theorem kummerAct_map_add {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {x y : E} (hx : x ∈ kummerExtension K G m h e)
    (hy : y ∈ kummerExtension K G m h e) : kummerAct σ (x + y) = kummerAct σ x + kummerAct σ y := by
  rw [kummerAct_eq_of_mem σ hx, kummerAct_eq_of_mem σ hy, kummerAct_eq_of_mem σ (add_mem hx hy)]
  have : (⟨x + y, add_mem hx hy⟩ : kummerExtension K G m h e) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [this, _root_.map_add]; rfl

theorem kummerAct_map_mul {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {x y : E} (hx : x ∈ kummerExtension K G m h e)
    (hy : y ∈ kummerExtension K G m h e) : kummerAct σ (x * y) = kummerAct σ x * kummerAct σ y := by
  rw [kummerAct_eq_of_mem σ hx, kummerAct_eq_of_mem σ hy, kummerAct_eq_of_mem σ (mul_mem hx hy)]
  have : (⟨x * y, mul_mem hx hy⟩ : kummerExtension K G m h e) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, _root_.map_mul]; rfl

theorem kummerAct_map_pow {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {x : E} (hx : x ∈ kummerExtension K G m h e) (n : ℕ) :
    kummerAct σ (x ^ n) = kummerAct σ x ^ n := by
  rw [kummerAct_eq_of_mem σ hx, kummerAct_eq_of_mem σ (pow_mem hx n)]
  have : (⟨x ^ n, pow_mem hx n⟩ : kummerExtension K G m h e) = ⟨x, hx⟩ ^ n := rfl
  rw [this, _root_.map_pow]; rfl

theorem kummerAct_injOn {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {x y : E} (hx : x ∈ kummerExtension K G m h e)
    (hy : y ∈ kummerExtension K G m h e) (hxy : kummerAct σ x = kummerAct σ y) : x = y := by
  rw [kummerAct_eq_of_mem σ hx, kummerAct_eq_of_mem σ hy] at hxy
  have := σ.injective (Subtype.ext hxy)
  exact congrArg Subtype.val this

theorem kummerAct_div_self_rootOfUnity_mem_base [IsAlgClosed k] {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ}
    {h : Fin t → E} {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {n : ℕ} (hn : 0 < n) {x c : E}
    (hx : x ∈ kummerExtension K G m h e) (hc : c ∈ K) (hc0 : c ≠ 0) (hxc : x ^ n = c) :
    (kummerAct σ x / x) ^ n = 1 ∧ kummerAct σ x / x ∈ K ∧ x ≠ 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hxc; exact hc0 hxc.symm
  have h1 : (kummerAct σ x / x) ^ n = 1 := by
    rw [div_pow, ← kummerAct_map_pow σ hx, hxc, kummerAct_of_mem_base σ hc, div_self hc0]
  exact ⟨h1, mem_intermediateField_of_pow_eq_one K hn h1, hx0⟩

theorem kummerGroup_eq_one_of_fixes_roots [IsAlgClosed k] {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ}
    {h : Fin t → E} {e : Fin t → ℕ} (hm : 0 < m) (he : ∀ a, 0 < e a)
    (hG : ∀ i, G i ∈ K ∧ G i ≠ 0) (hh : ∀ a, h a ∈ K ∧ h a ≠ 0)
    (n : Fin r' → E) (s : Fin t → E) (hn : ∀ i, n i ^ m = G i) (hs : ∀ a, s a ^ e a = h a)
    (σ : KummerGroup K G m h e) (hσn : ∀ i, kummerAct σ (n i) = n i) (hσs : ∀ a, kummerAct σ (s a) = s a) : σ = 1 := by
  have hfix : ∀ x ∈ kummerRoots G m h e, kummerAct σ x = x := by
    rintro x (⟨i, hx⟩ | ⟨a, hx⟩)
    · have hni := frameRoot_mem_kummerExtension K G m h e i (hn i)
      have hxL := frameRoot_mem_kummerExtension (e := e) K G m h i hx
      obtain ⟨-, -, hn0⟩ := kummerAct_div_self_rootOfUnity_mem_base σ hm hni (hG i).1 (hG i).2 (hn i)
      have hz : (x / n i) ^ m = 1 := by rw [div_pow, hx, hn i, div_self (hG i).2]
      have hzK := mem_intermediateField_of_pow_eq_one K hm hz
      have hxe : x = (x / n i) * n i := by field_simp
      have hzL : x / n i ∈ kummerExtension K G m h e := (kummerExtension K G m h e).algebraMap_mem ⟨_, hzK⟩
      rw [hxe, kummerAct_map_mul σ hzL hni, kummerAct_of_mem_base σ hzK, hσn i]
    · have hsa := equationRoot_mem_kummerExtension K G m h e a (hs a)
      obtain ⟨-, -, hs0⟩ := kummerAct_div_self_rootOfUnity_mem_base σ (he a) hsa (hh a).1 (hh a).2 (hs a)
      have hz : (x / s a) ^ e a = 1 := by rw [div_pow, hx, hs a, div_self (hh a).2]
      have hzK := mem_intermediateField_of_pow_eq_one K (he a) hz
      have hxe : x = (x / s a) * s a := by field_simp
      have hzL : x / s a ∈ kummerExtension K G m h e := (kummerExtension K G m h e).algebraMap_mem ⟨_, hzK⟩
      rw [hxe, kummerAct_map_mul σ hzL hsa, kummerAct_of_mem_base σ hzK, hσs a]
  have key : ((kummerExtension K G m h e).val.comp σ.toAlgHom) = (kummerExtension K G m h e).val := by
    refine IntermediateField.algHom_ext_of_eq_adjoin K
      (show kummerExtension K G m h e = IntermediateField.adjoin K (kummerRoots G m h e) from rfl) ?_
    intro x hx
    have := hfix x hx
    rw [kummerAct_eq_of_mem σ (IntermediateField.subset_adjoin K _ hx)] at this
    exact this
  ext y
  have := congrArg (fun f => f y) key
  simpa using this

noncomputable def kummerCharacter [IsAlgClosed k] {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ}
    {h : Fin t → E} {e : Fin t → ℕ} (hm : 0 < m) (he : ∀ a, 0 < e a)
    (hG : ∀ i, G i ∈ K ∧ G i ≠ 0) (hh : ∀ a, h a ∈ K ∧ h a ≠ 0)
    (n : Fin r' → E) (s : Fin t → E) (hn : ∀ i, n i ^ m = G i) (hs : ∀ a, s a ^ e a = h a) :
    KummerGroup K G m h e →* (Fin r' → Eˣ) × (Fin t → Eˣ) where
  toFun σ := (fun i => Units.mk0 (kummerAct σ (n i) / n i) (by
      have hni := frameRoot_mem_kummerExtension K G m h e i (hn i)
      obtain ⟨h1, -, -⟩ := kummerAct_div_self_rootOfUnity_mem_base σ hm hni (hG i).1 (hG i).2 (hn i)
      intro h0; rw [h0, zero_pow hm.ne'] at h1; exact zero_ne_one h1),
    fun a => Units.mk0 (kummerAct σ (s a) / s a) (by
      have hsa := equationRoot_mem_kummerExtension K G m h e a (hs a)
      obtain ⟨h1, -, -⟩ := kummerAct_div_self_rootOfUnity_mem_base σ (he a) hsa (hh a).1 (hh a).2 (hs a)
      intro h0; rw [h0, zero_pow (he a).ne'] at h1; exact zero_ne_one h1))
  map_one' := by
    ext i <;> simp only [kummerAct_one, Units.val_mk0, Prod.fst_one, Prod.snd_one, Pi.one_apply, Units.val_one]
    · have hni := frameRoot_mem_kummerExtension K G m h e i (hn i)
      obtain ⟨-, -, h0⟩ := kummerAct_div_self_rootOfUnity_mem_base (1 : KummerGroup K G m h e) hm hni (hG i).1 (hG i).2 (hn i)
      exact div_self h0
    · have hsa := equationRoot_mem_kummerExtension K G m h e i (hs i)
      obtain ⟨-, -, h0⟩ := kummerAct_div_self_rootOfUnity_mem_base (1 : KummerGroup K G m h e) (he i) hsa (hh i).1 (hh i).2 (hs i)
      exact div_self h0
  map_mul' σ τ := by
    ext i <;> simp only [Units.val_mk0, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul]
    · have hni := frameRoot_mem_kummerExtension K G m h e i (hn i)
      obtain ⟨-, hzK, h0⟩ := kummerAct_div_self_rootOfUnity_mem_base τ hm hni (hG i).1 (hG i).2 (hn i)
      have hzL : kummerAct τ (n i) / n i ∈ kummerExtension K G m h e := (kummerExtension K G m h e).algebraMap_mem ⟨_, hzK⟩
      have hτ : kummerAct τ (n i) = (kummerAct τ (n i) / n i) * n i := by field_simp
      rw [kummerAct_mul σ τ hni, hτ, kummerAct_map_mul σ hzL hni, kummerAct_of_mem_base σ hzK]
      field_simp
    · have hsa := equationRoot_mem_kummerExtension K G m h e i (hs i)
      obtain ⟨-, hzK, h0⟩ := kummerAct_div_self_rootOfUnity_mem_base τ (he i) hsa (hh i).1 (hh i).2 (hs i)
      have hzL : kummerAct τ (s i) / s i ∈ kummerExtension K G m h e := (kummerExtension K G m h e).algebraMap_mem ⟨_, hzK⟩
      have hτ : kummerAct τ (s i) = (kummerAct τ (s i) / s i) * s i := by field_simp
      rw [kummerAct_mul σ τ hsa, hτ, kummerAct_map_mul σ hzL hsa, kummerAct_of_mem_base σ hzK]
      field_simp

theorem kummerExtension_finite_isGalois_kummerCharacter_injective (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) : KummerExtensionFiniteAbelian K G m h e := by
  intro hk hk0 hE hm he hG hh
  haveI := hk; haveI := hk0; haveI := hE
  have hfin := kummerExtension_finiteDimensional K G m h e (fun i => (hG i).1) (fun a => (hh a).1) hm he
  have hgal := kummerExtension_isGalois K G m h e (fun i => (hG i).1) (fun a => (hh a).1) hm he

  have hemb : ∀ (n : Fin r' → E) (s : Fin t → E), (∀ i, n i ^ m = G i) → (∀ a, s a ^ e a = h a) →
      ∃ φ : KummerGroup K G m h e →* (Fin r' → Eˣ) × (Fin t → Eˣ), Function.Injective φ ∧
        ∀ σ : KummerGroup K G m h e,
          (∀ i, ((φ σ).1 i : E) ^ m = 1 ∧ ((φ σ).1 i : E) * n i = kummerAct σ (n i)) ∧
          (∀ a, ((φ σ).2 a : E) ^ e a = 1 ∧ ((φ σ).2 a : E) * s a = kummerAct σ (s a)) := by
    intro n s hn hs
    refine ⟨kummerCharacter hm he hG hh n s hn hs, ?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro σ hσ
      refine kummerGroup_eq_one_of_fixes_roots hm he hG hh n s hn hs σ (fun i => ?_) (fun a => ?_)
      · have := congrArg (fun p => ((p.1 i : Eˣ) : E)) hσ
        simp only [kummerCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Prod.fst_one, Pi.one_apply,
          Units.val_one] at this
        have hni := frameRoot_mem_kummerExtension K G m h e i (hn i)
        obtain ⟨-, -, h0⟩ := kummerAct_div_self_rootOfUnity_mem_base σ hm hni (hG i).1 (hG i).2 (hn i)
        rw [div_eq_one_iff_eq h0] at this; exact this
      · have := congrArg (fun p => ((p.2 a : Eˣ) : E)) hσ
        simp only [kummerCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Prod.snd_one, Pi.one_apply,
          Units.val_one] at this
        have hsa := equationRoot_mem_kummerExtension K G m h e a (hs a)
        obtain ⟨-, -, h0⟩ := kummerAct_div_self_rootOfUnity_mem_base σ (he a) hsa (hh a).1 (hh a).2 (hs a)
        rw [div_eq_one_iff_eq h0] at this; exact this
    · intro σ
      refine ⟨fun i => ?_, fun a => ?_⟩
      · have hni := frameRoot_mem_kummerExtension K G m h e i (hn i)
        obtain ⟨h1, -, h0⟩ := kummerAct_div_self_rootOfUnity_mem_base σ hm hni (hG i).1 (hG i).2 (hn i)
        simp only [kummerCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
        exact ⟨h1, div_mul_cancel₀ _ h0⟩
      · have hsa := equationRoot_mem_kummerExtension K G m h e a (hs a)
        obtain ⟨h1, -, h0⟩ := kummerAct_div_self_rootOfUnity_mem_base σ (he a) hsa (hh a).1 (hh a).2 (hs a)
        simp only [kummerCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
        exact ⟨h1, div_mul_cancel₀ _ h0⟩
  refine ⟨hfin, hgal, ?_, hemb⟩

  have hn : ∀ i, ∃ x : E, x ^ m = G i := fun i => IsAlgClosed.exists_pow_nat_eq (G i) hm
  have hs : ∀ a, ∃ x : E, x ^ e a = h a := fun a => IsAlgClosed.exists_pow_nat_eq (h a) (he a)
  choose n hn using hn
  choose s hs using hs
  obtain ⟨φ, hφ, -⟩ := hemb n s hn hs
  intro σ τ
  apply hφ
  rw [_root_.map_mul, _root_.map_mul, mul_comm]

end K1

end Foliation.AllRanks.Global.KummerCharts
