import Foliation.Curves.GaloisCharts.WeightedOrderValuation
import Foliation.Curves.GlobalStep.AbhyankarZariskiDivisorial

namespace Foliation.Curves.GaloisCharts

open IsLocalRing Statement.CompleteModels

universe u

section glue
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem isNonunitIn_localSubalgebra_iff_mem_maximalIdeal (O : Subalgebra k L) [IsLocalRing O] (z : O) :
    IsNonunitIn (O : Set L) (z : L) ↔ z ∈ maximalIdeal O := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  unfold IsNonunitIn
  constructor
  · rintro (h | h) hu
    · exact hu.ne_zero (Subtype.ext h)
    · obtain ⟨v, hv⟩ := hu.exists_right_inv
      apply h
      have hv' : (z : L) * (v : L) = 1 := by rw [← Subalgebra.coe_mul, hv]; rfl
      rw [inv_eq_of_mul_eq_one_right hv']
      exact v.2
  · intro hnu
    by_cases hz : (z : L) = 0
    · exact Or.inl hz
    · refine Or.inr (fun hinv => hnu ?_)
      exact isUnit_iff_exists_inv.2 ⟨⟨(z : L)⁻¹, hinv⟩, Subtype.ext (by simp [hz])⟩

theorem maximalIdealOf_localSubalgebra_eq_maximalIdeal (O : Subalgebra k L) [IsLocalRing O] : maximalIdealOf k O = maximalIdeal O := by
  unfold maximalIdealOf
  have : {x : O | IsNonunitIn (O : Set L) (x : L)} = (maximalIdeal O : Set O) := by
    ext z; exact isNonunitIn_localSubalgebra_iff_mem_maximalIdeal O z
  rw [this, Ideal.span_eq]

theorem derivation_eq_zero_of_isAlgebraic_charZero [CharZero k] [Algebra.IsAlgebraic k L] (δ : Derivation k L L) :
    δ = 0 := by
  ext z
  have hz : IsIntegral k z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hsep : (minpoly k z).Separable := Algebra.IsSeparable.isSeparable k z
  have h0 := δ.map_aeval (minpoly k z) z
  rw [minpoly.aeval, map_zero] at h0
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval k z)
  rw [Derivation.zero_apply]
  exact (smul_eq_zero.1 h0.symm).resolve_left hne

end glue

theorem withTopInt_pos_iff_one_le (t : WithTop ℤ) : 0 < t ↔ (((1 : ℕ) : ℤ) : WithTop ℤ) ≤ t := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe t => norm_cast

theorem notGoodDerivationHasIncreasingDivisorialValuation_of_weightedOrder (hWQ : RegularParamsWeightedGradedIsPolynomial.{u}) (hWV : WeightedOrderIsValuation.{u}) (hAd : ExistsParamsAdaptedToNilpotentLeibnizMap.{u}) (hSt : LeibnizMapRaisesWeightedOrder.{u})
    (hRI : WeightedResiduesAlgIndependent.{u}) (hDim : KrullDimClosedPointEqTrdeg.{u}) : NotGoodDerivationHasIncreasingDivisorialValuation.{u} := by
  intro k L _ _ _ _ A hAfg hAfrac P hP O hO hreg δ hδ0 hδO hng
  haveI := hreg

  have hAO : ∀ a ∈ A, a ∈ O := fun a ha => by
    have : a ∈ (O : Set L) := by
      rw [hO]
      exact ⟨⟨a, ha⟩, 1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
    exact this
  haveI : IsFractionRing O L := IsFractionRing.of_field O L (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hAfrac z
    exact ⟨⟨a, hAO a ha⟩, ⟨b, hAO b hb⟩, rfl⟩)
  have : Infinite k := CharZero.infinite k
  have hinf : Infinite (ResidueField O) :=
    Infinite.of_injective (algebraMap k (ResidueField O)) (algebraMap k (ResidueField O)).injective
  obtain ⟨n, hdimO, htr⟩ := hDim k L A hAfg hAfrac P hP O hO hreg

  let θ : O → O := fun a => ⟨δ a, hδO a a.2⟩
  have hθc : ∀ a : O, ((θ a : O) : L) = δ a := fun a => rfl
  have hθadd : ∀ a b, θ (a + b) = θ a + θ b := fun a b => Subtype.ext (by simp [θ])
  have hθmul : ∀ a b, θ (a * b) = a * θ b + b * θ a := fun a b =>
    Subtype.ext (by simp [θ, Derivation.leibniz, smul_eq_mul])
  have hθit : ∀ (j : ℕ) (z : O), ((θ^[j] z : O) : L) = (⇑δ)^[j] (z : L) := by
    intro j; induction j with
    | zero => intro z; rfl
    | succ j ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hθc, ih]

  unfold IsLogCanonicalAt at hng
  push Not at hng
  obtain ⟨hng1, r, hng2⟩ := hng
  have hθm : ∀ a, θ a ∈ maximalIdeal O := fun a => (isNonunitIn_localSubalgebra_iff_mem_maximalIdeal O (θ a)).1 (hng1 a a.2)
  have hθr : ∃ r : ℕ, ∀ z ∈ maximalIdeal O, θ^[r] z ∈ maximalIdeal O ^ 2 := by
    refine ⟨r, fun z hz => ?_⟩
    obtain ⟨y, hy, hyz⟩ := hng2 z z.2 ((isNonunitIn_localSubalgebra_iff_mem_maximalIdeal O z).2 hz)
    rw [maximalIdealOf_localSubalgebra_eq_maximalIdeal] at hy
    have : y = θ^[r] z := Subtype.ext (by rw [hyz, hθit])
    exact this ▸ hy

  have hn : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    rw [h0', Nat.cast_zero, trdeg_eq_zero_iff] at htr
    exact hδ0 (derivation_eq_zero_of_isAlgebraic_charZero δ)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, w, hspan, hw, hθx, i0, j0, hij⟩ := hAd O (m + 1) hdimO hn θ hθadd hθmul hθm hθr
  have hwq : WeightedGradedIsPolynomial x w := hWQ O (m + 1) x hspan hdimO hinf w hw
  obtain ⟨μ, hμ⟩ := hWV O L (m + 1) x w hspan hw hwq
  have hstab := hSt O (m + 1) x w θ hθadd hθmul (fun a => maximalIdeal_le_weightedIdeal_one x w hspan hw (hθm a)) hθx

  have hV0 : ∀ f : O, 0 ≤ μ (algebraMap O L f) := fun f => by
    have := (hμ f 0).1 (by rw [weightedIdeal_zero]; trivial)
    simpa using this
  have hfin : ∀ f : O, f ≠ 0 → ∃ e : ℕ, μ (algebraMap O L f) = (((e : ℕ) : ℤ) : WithTop ℤ) := by
    intro f hf
    have hne : μ (algebraMap O L f) ≠ ⊤ := by
      rw [Ne, AddValuation.top_iff]
      exact (map_ne_zero_iff _ (IsFractionRing.injective O L)).2 hf
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
    have h0 := hV0 f
    rw [← hz] at h0 ⊢
    have : 0 ≤ z := by exact_mod_cast h0
    exact ⟨z.toNat, by rw [Int.toNat_of_nonneg this]⟩
  have hexact : ∀ (f : O) (e : ℕ), f ∈ weightedIdeal x w e → f ∉ weightedIdeal x w (e + 1) →
      μ (algebraMap O L f) = (((e : ℕ) : ℤ) : WithTop ℤ) := by
    intro f e h1 h2
    rw [hμ] at h1 h2
    push Not at h2
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h2)
    rw [← hz] at h1 h2 ⊢
    norm_cast at h1 h2 ⊢
    omega
  have hδO' : ∀ f : O, f ≠ 0 → ∃ e : ℕ, μ (algebraMap O L f) = (((e : ℕ) : ℤ) : WithTop ℤ) ∧
      (((e + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ μ (δ (algebraMap O L f)) := by
    intro f hf
    obtain ⟨e, he⟩ := hfin f hf
    refine ⟨e, he, ?_⟩
    have h1 : f ∈ weightedIdeal x w e := (hμ f e).2 (le_of_eq he.symm)
    have h2 := hstab e f h1
    exact (hμ (θ f) (e + 1)).1 h2

  have hxval : ∀ i, μ (algebraMap O L (x i)) = (((w i : ℕ) : ℤ) : WithTop ℤ) := by
    intro i
    refine hexact (x i) (w i) (param_mem_weightedIdeal_weight x w i) (fun hx => ?_)
    have hc := hwq (w i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X _ _ _)
      (by rwa [MvPolynomial.eval_X]) (Finsupp.single i 1)
    rw [MvPolynomial.coeff_X, if_pos rfl] at hc
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 hc)
  have hxne : ∀ i, algebraMap O L (x i) ≠ 0 := by
    intro i h0
    have := hxval i
    rw [h0, AddValuation.map_zero] at this
    exact WithTop.top_ne_coe this

  set g : L := (algebraMap O L (x j0)) ^ 2 / algebraMap O L (x i0) with hg
  have hg1 : μ g = ((1 : ℤ) : WithTop ℤ) := by
    rw [hg, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_inv, hxval, hxval]
    rw [← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    congr 1
    simp only [nsmul_eq_mul]
    push_cast
    omega
  have hsurj : ∀ z : ℤ, ∃ f : L, μ f = (z : WithTop ℤ) := by
    intro z
    refine ⟨g ^ z, ?_⟩
    rcases z with c | c
    · rw [Int.ofNat_eq_natCast, zpow_natCast, AddValuation.map_pow, hg1, ← WithTop.coe_nsmul]
      simp
    · rw [zpow_negSucc, AddValuation.map_inv, AddValuation.map_pow, hg1, ← WithTop.coe_nsmul,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1
      simp [Int.negSucc_eq]

  have htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0 := by
    intro c hc
    have e1 : algebraMap k L c = algebraMap O L (algebraMap k O c) := (IsScalarTower.algebraMap_apply k O L c)
    have e2 : algebraMap k L c⁻¹ = algebraMap O L (algebraMap k O c⁻¹) := (IsScalarTower.algebraMap_apply k O L _)
    have h1 := hV0 (algebraMap k O c)
    have h2 := hV0 (algebraMap k O c⁻¹)
    rw [← e1] at h1
    rw [← e2, map_inv₀, AddValuation.map_inv] at h2
    have hne : μ (algebraMap k L c) ≠ ⊤ := by
      rw [Ne, AddValuation.top_iff]; exact (map_ne_zero_iff _ (algebraMap k L).injective).2 hc
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hz] at h1 h2 ⊢
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at h2
    norm_cast at h1 h2 ⊢
    omega

  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  have hcard : Cardinal.mk s = ((m + 1 : ℕ) : Cardinal) := by rw [hs.cardinalMk_eq_trdeg, htr]
  obtain ⟨es⟩ := Cardinal.mk_eq_nat_iff.1 hcard
  have hb : IsTranscendenceBasis k ((Subtype.val : s → L) ∘ es.symm) := hs.comp_equiv es.symm

  have hFG : (⊤ : IntermediateField k L).FG := by
    obtain ⟨t, ht⟩ := hAfg
    refine ⟨t, eq_top_iff.2 (fun z _ => ?_)⟩
    obtain ⟨a, ha, b, hb', -, rfl⟩ := hAfrac z
    have hle := IntermediateField.algebra_adjoin_le_adjoin k (t : Set L)
    rw [ht] at hle
    exact div_mem (hle ha) (hle hb')

  have hy := hRI k O L m x w hspan hw hwq μ hμ i0
  have hdiv : IsDivisorial k μ := GlobalStep.divisorialOfIntValueGroupResidueTrdeg k L hFG m _ hb μ htriv hsurj _ hy
  refine ⟨μ, hdiv, ?_, ?_⟩
  ·
    intro z hz
    have hz' : z = algebraMap O L ⟨z, hz⟩ := rfl
    refine ⟨hz' ▸ hV0 ⟨z, hz⟩, ?_⟩
    rw [hz', withTopInt_pos_iff_one_le, ← hμ, weightedIdeal_one_eq_maximalIdeal x w hspan hw]
    exact (isNonunitIn_localSubalgebra_iff_mem_maximalIdeal O ⟨z, hz⟩).symm
  ·
    intro f hf
    obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := O) f
    have hbne : b ≠ 0 := nonZeroDivisors.ne_zero hb0
    have hane : a ≠ 0 := by
      rintro rfl; simp at hf
    obtain ⟨ea, hea, hda⟩ := hδO' a hane
    obtain ⟨eb, heb, hdb⟩ := hδO' b hbne
    set A' := algebraMap O L a
    set B' := algebraMap O L b
    have hB0 : B' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).2 hbne
    have hval : μ (A' / B') = (((ea : ℤ) - eb : ℤ) : WithTop ℤ) := by
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hea, heb, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
        ← WithTop.coe_add]
      congr 1
    have hsub : ((((ea : ℤ) + eb + 1 : ℤ)) : WithTop ℤ) ≤ μ (B' • δ A' - A' • δ B') := by
      refine le_trans (le_min ?_ ?_) (AddValuation.map_sub μ _ _)
      · rw [smul_eq_mul, AddValuation.map_mul, heb]
        calc ((((ea : ℤ) + eb + 1 : ℤ)) : WithTop ℤ) = ((eb : ℤ) : WithTop ℤ) + (((ea + 1 : ℕ) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; congr 1 <;> push_cast <;> ring
          _ ≤ _ := add_le_add le_rfl hda
      · rw [smul_eq_mul, AddValuation.map_mul, hea]
        calc ((((ea : ℤ) + eb + 1 : ℤ)) : WithTop ℤ) = ((ea : ℤ) : WithTop ℤ) + (((eb + 1 : ℕ) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; congr 1 <;> push_cast <;> ring
          _ ≤ _ := add_le_add le_rfl hdb
    rw [hval, Derivation.leibniz_div, smul_eq_mul, AddValuation.map_mul, AddValuation.map_pow,
      AddValuation.map_inv, heb]
    calc (((ea : ℤ) - eb : ℤ) : WithTop ℤ) < (((ea : ℤ) - eb + 1 : ℤ) : WithTop ℤ) := by
          exact_mod_cast (lt_add_one _)
      _ = 2 • (-(((eb : ℤ)) : WithTop ℤ)) + ((((ea : ℤ) + eb + 1 : ℤ)) : WithTop ℤ) := by
          rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_nsmul, ← WithTop.coe_add]; congr 1; rw [smul_neg, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := add_le_add le_rfl hsub

end Foliation.Curves.GaloisCharts
