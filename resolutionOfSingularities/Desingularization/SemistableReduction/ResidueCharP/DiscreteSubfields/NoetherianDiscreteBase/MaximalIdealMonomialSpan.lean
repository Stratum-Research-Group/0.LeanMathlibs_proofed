import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.LogCoordTaylorData
import Desingularization.SemistableReduction.LevelModels.RationalCones.LevelMonoidFG

open scoped BigOperators NNReal
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

private theorem exists_eq_uniformizer_zpow_mul_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) (x : k) (h0 : x ≠ 0) :
    ∃ (n : ℤ) (w : k), vk w = 1 ∧ x = Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * w := by
  by_cases h1 : vk x ≤ 1
  · obtain ⟨n, w, hw, h⟩ := hD.eq_uniformizer_pow_mul x h0 h1
    exact ⟨n, w, hw, by rw [zpow_natCast]; exact h⟩
  · have hi1 : vk x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h1))
    obtain ⟨n, w, hw, h⟩ := hD.eq_uniformizer_pow_mul x⁻¹ (inv_ne_zero h0) hi1
    refine ⟨-(n : ℤ), w⁻¹, by rw [map_inv₀, hw, inv_one], ?_⟩
    rw [zpow_neg, zpow_natCast, ← mul_inv, ← h, inv_inv]

private theorem prod_zpow_eq_zpow_sum_of_ne_zero {ι : Type} (S : Finset ι) (x : ℝ≥0) (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ S, x ^ f i = x ^ ∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ hx, ih]

namespace LogCoordTaylorData
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk)

private theorem uniformizer_base_ne_zero : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)

private theorem fieldMonomial_add_eq_mul (p q : ℤ × (Q.TaylorIndex → ℤ)) : Q.fieldMonomial (p + q) = Q.fieldMonomial p * Q.fieldMonomial q := by
  simp only [fieldMonomial, laurentMonomial, Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul,
    zpow_add₀ (uniformizer_base_ne_zero (vk := vk)), map_mul]
  ring

private theorem fieldMonomial_eq_monomialTerm_uniformizer_zpow_mul_prod (p : ℤ × (Q.TaylorIndex → ℤ)) : Q.fieldMonomial p =
    monomialTerm Q.L.e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ p.1, fun i => p.2 (Sum.inl i)) *
      ∏ j, ((Units.mk0 (Q.L.y j) (Q.hy j) ^ p.2 (Sum.inr (Sum.inl j)) : Kˣ) : K) := by
  rw [fieldMonomial, laurentMonomial, Fintype.prod_sum_type, Fintype.prod_sum_type, monomialTerm]
  simp only [coordUnit, Sum.elim_inl, Sum.elim_inr, one_zpow, Finset.prod_const_one, mul_one, Units.val_mul,
    Units.coe_prod, mul_assoc]

private theorem prod_freeParameters_zpow_mem {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) :
    ∏ j, ((Units.mk0 (Q.L.y j) (Q.hy j) ^ p.2 (Sum.inr (Sum.inl j)) : Kˣ) : K) ∈ Q.R := by
  refine prod_mem fun j _ => ?_
  rw [← Int.toNat_of_nonneg (hp.2.1 j), zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
  exact pow_mem (Q.freeParameters_mem j) _

private theorem fieldMonomial_mem_of_isExponent {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) : Q.fieldMonomial p ∈ Q.R := by
  rw [fieldMonomial_eq_monomialTerm_uniformizer_zpow_mul_prod]
  exact Q.R.mul_mem (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem Q.L hp.1) (Q.prod_freeParameters_zpow_mem hp)

private theorem coe_monomial_of_isExponent {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) : ((Q.monomial p : Q.R) : K) = Q.fieldMonomial p := by
  have h : Q.IsExponent p ∧ Q.fieldMonomial p ∈ Q.R := ⟨hp, Q.fieldMonomial_mem_of_isExponent hp⟩
  simp only [monomial, dif_pos h]

private def paramMonomialExponent (n : ℤ) (a : Fin Q.L.r → ℤ) : ℤ × (Q.TaylorIndex → ℤ) := (n, Sum.elim a (fun _ => 0))

private def freeParameterSingleExponent (j : Fin Q.L.c) : ℤ × (Q.TaylorIndex → ℤ) := (0, Pi.single (Sum.inr (Sum.inl j)) 1)

private theorem isExponent_emb {n : ℤ} {a : Fin Q.L.r → ℤ} (h : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, a) ∈ Q.L.monoid) : Q.IsExponent (Q.paramMonomialExponent n a) :=
  ⟨by simpa [paramMonomialExponent] using h, fun _ => by simp [paramMonomialExponent], fun _ => by simp [paramMonomialExponent]⟩

private theorem fieldMonomial_emb (n : ℤ) (a : Fin Q.L.r → ℤ) : Q.fieldMonomial (Q.paramMonomialExponent n a) = monomialTerm Q.L.e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, a) := by
  rw [fieldMonomial_eq_monomialTerm_uniformizer_zpow_mul_prod]; simp [paramMonomialExponent]

private theorem mk_one_zero_mem_monoid : ((1 : k), (0 : Fin Q.L.r → ℤ)) ∈ Q.L.monoid := by
  intro s; simp

private theorem isExponent_single_freeParameter (j : Fin Q.L.c) : Q.IsExponent (Q.freeParameterSingleExponent j) := by
  refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
  · have : (fun i => (Q.freeParameterSingleExponent j).2 (Sum.inl i)) = (0 : Fin Q.L.r → ℤ) := by funext i; simp [freeParameterSingleExponent]
    rw [this]; simpa [freeParameterSingleExponent] using Q.mk_one_zero_mem_monoid
  · by_cases h : j' = j
    · subst h; simp [freeParameterSingleExponent]
    · simp [freeParameterSingleExponent, h]
  · simp [freeParameterSingleExponent]

private theorem single_freeParameter_ne_zero (j : Fin Q.L.c) : Q.freeParameterSingleExponent j ≠ 0 := by
  intro h
  have := congrFun (congrArg Prod.snd h) (Sum.inr (Sum.inl j))
  simp [freeParameterSingleExponent] at this

private theorem fieldMonomial_single_freeParameter (j : Fin Q.L.c) : Q.fieldMonomial (Q.freeParameterSingleExponent j) = Q.L.y j := by
  rw [fieldMonomial, laurentMonomial, Finset.prod_eq_single (Sum.inr (Sum.inl j))]
  · simp [coordUnit, freeParameterSingleExponent]
  · intro b _ hb; simp only [freeParameterSingleExponent]; rw [Pi.single_eq_of_ne hb, zpow_zero]
  · simp

private theorem mem_maximalIdeal_iff_coe_mem_nonunitsIn [IsLocalRing Q.R] (x : Q.R) : x ∈ maximalIdeal Q.R ↔ (x : K) ∈ nonunitsIn Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, nonunitsIn, Set.mem_ofPred_eq, Q.isU_iff]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

private theorem monomialTerm_uniformizer_zpow_mem_nonunitsIn (hm : Q.L.m ≠ 0) {n : ℤ} {a : Fin Q.L.r → ℤ} (h : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, a) ∈ Q.L.monoid)
    (h0 : ¬ (n = 0 ∧ a = 0)) : monomialTerm Q.L.e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, a) ∈ nonunitsIn Q.R := by
  have hne : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n ≠ 0 := zpow_ne_zero _ uniformizer_base_ne_zero
  refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem_nonunitsIn_of_inv_not_mem_monoid Q.L h hne fun hu => h0 ?_
  have ha : a = 0 := Q.L.sharp _ h hne hu
  refine ⟨?_, ha⟩
  subst ha
  have h1 := h ⟨0, Nat.pos_of_ne_zero hm⟩
  have h2 := hu ⟨0, Nat.pos_of_ne_zero hm⟩
  simp only [Pi.zero_apply, neg_zero, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀, map_zpow₀] at h1 h2
  have hp0 : 0 < vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 uniformizer_base_ne_zero
  have hlt : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)
  rw [← zpow_neg] at h2
  rw [zpow_le_one_iff_right_of_lt_one₀ hp0 hlt] at h1 h2
  omega

private theorem maximalIdeal_eq_span_monomial_of_isDiscreteBase [IsLocalRing Q.R] (hD : IsDiscreteBase vk) (hm : Q.L.m ≠ 0) :
    maximalIdeal Q.R = Ideal.span {x | ∃ p, Q.IsExponent p ∧ p ≠ 0 ∧ x = Q.monomial p} := by
  apply le_antisymm
  · intro x hx
    rw [mem_maximalIdeal_iff_coe_mem_nonunitsIn, Q.L.maxl] at hx
    have key : ∀ z ∈ Submodule.span Q.R ({f | ∃ q ∈ polytopeMonoid vk Q.L.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk Q.L.t ∧ f = monomialTerm Q.L.e q} ∪
        Set.range Q.L.y), ∃ w ∈ Ideal.span {x | ∃ p, Q.IsExponent p ∧ p ≠ 0 ∧ x = Q.monomial p}, (w : K) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨⟨c, a⟩, hq, hc0, hu, rfl⟩ | ⟨j, rfl⟩
        · simp only at hc0 hu
          obtain ⟨n, w, hw, rfl⟩ := exists_eq_uniformizer_zpow_mul_of_isDiscreteBase hD c hc0
          have hv : Q.IsExponent (Q.paramMonomialExponent n a) := Q.isExponent_emb (by
            intro s
            have := hq s
            simp only at this ⊢
            rw [map_mul, map_mul, hw, mul_one, ← map_mul] at this
            exact this)
          have hne : Q.paramMonomialExponent n a ≠ 0 := by
            intro h
            have hn : n = 0 := congrArg Prod.fst h
            have ha : a = 0 := by
              funext i; have := congrFun (congrArg Prod.snd h) (Sum.inl i); simpa [paramMonomialExponent] using this
            subst hn; subst ha
            apply hu
            intro s
            simp [hw]
          refine ⟨⟨algebraMap k K w, Q.R.algebraMap_mem (⟨w, hw.le⟩ : vk.integer)⟩ * Q.monomial (Q.paramMonomialExponent n a),
            Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hv, hne, rfl⟩), ?_⟩
          rw [MulMemClass.coe_mul, coe_monomial_of_isExponent _ hv, fieldMonomial_emb]
          simp only [monomialTerm, map_mul]
          ring
        · exact ⟨Q.monomial (Q.freeParameterSingleExponent j), Ideal.subset_span ⟨_, Q.isExponent_single_freeParameter j, Q.single_freeParameter_ne_zero j, rfl⟩, by
            rw [coe_monomial_of_isExponent _ (Q.isExponent_single_freeParameter j), fieldMonomial_single_freeParameter]⟩
      | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
      | add x y _ _ hx _root_.Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion.LogCoordTaylorData.hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion.LogCoordTaylorData.hy
        exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨r * a, Ideal.mul_mem_left _ _ ha, rfl⟩
    obtain ⟨w, hw, hwx⟩ := key _ hx
    rwa [show x = w from Subtype.ext hwx.symm]
  · rw [Ideal.span_le]
    rintro x ⟨p, hp, hp0, rfl⟩
    refine (mem_maximalIdeal_iff_coe_mem_nonunitsIn Q _).2 ?_
    rw [coe_monomial_of_isExponent _ hp]
    by_cases hb : p.1 = 0 ∧ (fun i => p.2 (Sum.inl i)) = 0
    · have : ∃ j, p.2 (Sum.inr (Sum.inl j)) ≠ 0 := by
        by_contra h
        push Not at h
        apply hp0
        refine Prod.ext hb.1 ?_
        funext i
        rcases i with a | j | j
        · exact congrFun hb.2 a
        · exact h j
        · exact hp.2.2 j
      obtain ⟨j, hj⟩ := this
      have hv : Q.IsExponent (p - Q.freeParameterSingleExponent j) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have h1 : (fun i => (p - Q.freeParameterSingleExponent j).2 (Sum.inl i)) = fun i => p.2 (Sum.inl i) := by funext i; simp [freeParameterSingleExponent]
          have h2 : (p - Q.freeParameterSingleExponent j).1 = p.1 := by simp [freeParameterSingleExponent]
          rw [h1, h2]; exact hp.1
        · have h1 := hp.2.1 j'
          by_cases hjj : j' = j
          · subst hjj; simp [freeParameterSingleExponent]; omega
          · simp [freeParameterSingleExponent, hjj, h1]
        · simp [freeParameterSingleExponent, hp.2.2 j']
      have he : p = (p - Q.freeParameterSingleExponent j) + Q.freeParameterSingleExponent j := by abel
      rw [he, fieldMonomial_add_eq_mul, fieldMonomial_single_freeParameter]
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.mul_mem_nonunitsIn Q.L (Q.fieldMonomial_mem_of_isExponent hv) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.freeParameters_mem_nonunitsIn Q.L j)
    · rw [fieldMonomial_eq_monomialTerm_uniformizer_zpow_mul_prod, mul_comm]
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.mul_mem_nonunitsIn Q.L (Q.prod_freeParameters_zpow_mem hp) (Q.monomialTerm_uniformizer_zpow_mem_nonunitsIn hm hp.1 hb)

private theorem valuation_uniformizer_zpow_mul_prod (tt : Fin Q.L.m → Fin Q.L.r → ℤ)
    (htt : ∀ s i, vk (Q.L.t s i : k) = vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ tt s i) (n : ℤ) (a : Fin Q.L.r → ℤ) (s : Fin Q.L.m) :
    vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * ((∏ i, Q.L.t s i ^ a i : kˣ) : k)) = vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ (n + ∑ i, a i * tt s i) := by
  have hne : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := (Valuation.ne_zero_iff _).2 uniformizer_base_ne_zero
  rw [map_mul, map_zpow₀, Units.coe_prod, map_prod, zpow_add₀ hne, ← prod_zpow_eq_zpow_sum_of_ne_zero _ _ hne]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, htt, ← zpow_mul, mul_comm]

private def levelExponentHom : (Fin (Q.L.r + 1) → ℤ) →+ ℤ × (Q.TaylorIndex → ℤ) where
  toFun b := Q.paramMonomialExponent (b (Fin.last _)) (fun i => b (Fin.castSucc i))
  map_zero' := by
    refine Prod.ext rfl ?_
    funext i; rcases i with i | i <;> simp [paramMonomialExponent]
  map_add' a b := by
    refine Prod.ext rfl ?_
    funext i; rcases i with i | i <;> simp [paramMonomialExponent]

private theorem mem_monoid_iff_mem_levelMonoid (tt : Fin Q.L.m → Fin Q.L.r → ℤ)
    (htt : ∀ s i, vk (Q.L.t s i : k) = vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ tt s i) (b : Fin (Q.L.r + 1) → ℤ) :
    (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ b (Fin.last _), fun i => b (Fin.castSucc i)) ∈ Q.L.monoid ↔ b ∈ Desingularization.SemistableReduction.LevelSubrings.levelMonoid tt := by
  have hp0 : 0 < vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 uniformizer_base_ne_zero
  have hlt : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)
  rw [Desingularization.SemistableReduction.LevelSubrings.mem_levelMonoid_iff]
  refine forall_congr' fun s => ?_
  show vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ b (Fin.last _) * ((∏ i, Q.L.t s i ^ b (Fin.castSucc i) : kˣ) : k)) ≤ 1 ↔ _
  rw [Q.valuation_uniformizer_zpow_mul_prod tt htt, zpow_le_one_iff_right_of_lt_one₀ hp0 hlt]
  rfl

private theorem exists_finset_isExponent_mem_closure (hD : IsDiscreteBase vk) : ∃ G : Finset (ℤ × (Q.TaylorIndex → ℤ)), (∀ g ∈ G, Q.IsExponent g ∧ g ≠ 0) ∧
    ∀ p, Q.IsExponent p → p ∈ AddSubmonoid.closure (G : Set (ℤ × (Q.TaylorIndex → ℤ))) := by
  classical
  have hex : ∀ s i, ∃ n : ℤ, vk (Q.L.t s i : k) = vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n := by
    intro s i
    obtain ⟨n, w, hw, h⟩ := exists_eq_uniformizer_zpow_mul_of_isDiscreteBase hD (Q.L.t s i : k) (Units.ne_zero _)
    exact ⟨n, by rw [h, map_mul, hw, mul_one, map_zpow₀]⟩
  choose tt htt using hex
  obtain ⟨G0, hG0, -⟩ := (Desingularization.SemistableReduction.LevelSubrings.levelMonoid_fg tt).exists_minimal_closure_eq
  set G := (G0.filter (· ≠ 0)).image Q.levelExponentHom ∪ Finset.univ.image Q.freeParameterSingleExponent with hG
  refine ⟨G, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨ha1, ha0⟩ := Finset.mem_filter.1 ha
      have hm : a ∈ Desingularization.SemistableReduction.LevelSubrings.levelMonoid tt := hG0 ▸ AddSubmonoid.subset_closure ha1
      refine ⟨Q.isExponent_emb ((Q.mem_monoid_iff_mem_levelMonoid tt htt a).2 hm), ?_⟩
      intro h0; apply ha0; funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact congrArg Prod.fst h0
      · have := congrFun (congrArg Prod.snd h0) (Sum.inl i); simpa [levelExponentHom, paramMonomialExponent] using this
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      exact ⟨Q.isExponent_single_freeParameter j, Q.single_freeParameter_ne_zero j⟩
  · intro p hp
    have hemb : ∀ b ∈ AddSubmonoid.closure (G0 : Set (Fin (Q.L.r + 1) → ℤ)),
        Q.levelExponentHom b ∈ AddSubmonoid.closure (G : Set (ℤ × (Q.TaylorIndex → ℤ))) := by
      intro b hb
      induction hb using AddSubmonoid.closure_induction with
      | mem g hg =>
        by_cases h0 : g = 0
        · subst h0; rw [map_zero]; exact AddSubmonoid.zero_mem _
        · exact AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, h0⟩, rfl⟩)))
      | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
      | add x y _ _ hx _root_.Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion.LogCoordTaylorData.hy => rw [map_add]; exact AddSubmonoid.add_mem _ hx _root_.Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion.LogCoordTaylorData.hy
    set b : Fin (Q.L.r + 1) → ℤ := fun j => Fin.lastCases (motive := fun _ => ℤ) p.1 (fun i => p.2 (Sum.inl i)) j with hb
    have hbl : b (Fin.last _) = p.1 := by simp [hb]
    have hbc : ∀ i, b (Fin.castSucc i) = p.2 (Sum.inl i) := fun i => by simp [hb]
    have hbQ : b ∈ Desingularization.SemistableReduction.LevelSubrings.levelMonoid tt := by
      rw [← Q.mem_monoid_iff_mem_levelMonoid tt htt, hbl]
      simp only [hbc]
      exact hp.1
    have hsplit : p = Q.levelExponentHom b + ∑ j, (p.2 (Sum.inr (Sum.inl j))).toNat • Q.freeParameterSingleExponent j := by
      refine Prod.ext ?_ ?_
      · simp [levelExponentHom, paramMonomialExponent, freeParameterSingleExponent, hbl, Prod.fst_sum]
      · funext i
        rcases i with a | j | j
        · simp [levelExponentHom, paramMonomialExponent, freeParameterSingleExponent, hbc, Prod.snd_sum, Finset.sum_apply]
        · simp only [levelExponentHom, paramMonomialExponent, freeParameterSingleExponent, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
            Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq, zero_add]
          rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
          simp [Int.toNat_of_nonneg (hp.2.1 j)]
        · simp [levelExponentHom, paramMonomialExponent, freeParameterSingleExponent, Prod.snd_sum, Finset.sum_apply, hp.2.2 j]
    rw [hsplit]
    refine AddSubmonoid.add_mem _ (hemb _ (hG0 ▸ hbQ)) (AddSubmonoid.sum_mem _ fun j _ => ?_)
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)))) _

end LogCoordTaylorData

theorem maximalIdealSpanByMonomials : MaximalIdealSpanByMonomials.{u} := by
  intro k K _ vk _ _ _ _ Q _ _ hD hm
  exact Q.maximalIdeal_eq_span_monomial_of_isDiscreteBase hD hm

theorem exponentMonoidFG : ExponentMonoidFG.{u} := by
  intro k K _ vk _ _ _ Q hD _
  exact Q.exists_finset_isExponent_mem_closure hD

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
