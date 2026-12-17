import Foliation.Curves.GaloisCharts.DerivationRaisingDivisorialValuation

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.CompleteModels Curves.GaloisCharts

section StabDown

variable {O : Type*} [CommRing O] {n : ℕ} {x : Fin n → O} {w : Fin n → ℕ} {θ : O → O}

theorem derivation_mul_mem_Iw (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a) {a b : ℕ} {f g : O}
    (hf : f ∈ weightedIdeal x w a) (hθf : θ f ∈ weightedIdeal x w (a - 1)) (hg : g ∈ weightedIdeal x w b) (hθg : θ g ∈ weightedIdeal x w (b - 1)) :
    θ (f * g) ∈ weightedIdeal x w (a + b - 1) := by
  rw [hmul]
  refine add_mem ?_ ?_
  · exact weightedIdeal_antitone x w (by omega) (mul_mem_weightedIdeal_add x w hf hθg)
  · exact weightedIdeal_antitone x w (by omega) (mul_mem_weightedIdeal_add x w hg hθf)

theorem derivation_monomial_mem_Iw (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hx : ∀ i, θ (x i) ∈ weightedIdeal x w (w i - 1)) (α : Fin n →₀ ℕ) :
    θ (paramMonomial x α) ∈ weightedIdeal x w (Finsupp.weight w α - 1) := by
  induction α using Finsupp.induction with
  | zero =>
    have : paramMonomial x (0 : Fin n →₀ ℕ) = 1 := Finsupp.prod_zero_index
    rw [this, leibnizMap_one_eq_zero hmul]; exact zero_mem _
  | single_add i e β _ _ ih =>
    have hwt : ∀ k : ℕ, Finsupp.weight w (Finsupp.single i k) = k * w i := by
      intro k; simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    have hmem : ∀ k : ℕ, x i ^ k ∈ weightedIdeal x w (k * w i) := by
      intro k
      have := paramMonomial_mem_weightedIdeal x w (a := k * w i) (α := Finsupp.single i k) (le_of_eq (hwt k).symm)
      rwa [paramMonomial_single] at this
    have hpow : ∀ k : ℕ, θ (x i ^ k) ∈ weightedIdeal x w (k * w i - 1) := by
      intro k
      induction k with
      | zero => rw [pow_zero, leibnizMap_one_eq_zero hmul]; exact zero_mem _
      | succ k ihk =>
        rw [pow_succ]
        have := derivation_mul_mem_Iw hmul (hmem k) ihk (param_mem_weightedIdeal_weight x w i) (hx i)
        rwa [show k * w i + w i = (k + 1) * w i by ring] at this
    rw [paramMonomial_add, paramMonomial_single, map_add, hwt]
    exact derivation_mul_mem_Iw hmul (hmem e) (hpow e) (paramMonomial_mem_weightedIdeal x w le_rfl) ih

theorem derivation_mem_Iw_pred (hadd : ∀ a b, θ (a + b) = θ a + θ b) (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hx : ∀ i, θ (x i) ∈ weightedIdeal x w (w i - 1)) : ∀ a, ∀ f ∈ weightedIdeal x w a, θ f ∈ weightedIdeal x w (a - 1) := by
  intro a f hf
  unfold weightedIdeal at hf
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨α, hα, rfl⟩ := hz
    exact weightedIdeal_antitone x w (by omega) (derivation_monomial_mem_Iw hmul hx α)
  | zero => rw [leibnizMap_zero_of_additive hadd]; exact zero_mem _
  | add y z _ _ hy hz => rw [hadd]; exact add_mem hy hz
  | smul c z hz ih =>
    rw [smul_eq_mul, hmul]
    refine add_mem (Ideal.mul_mem_left _ _ ih) ?_
    have hz' : z ∈ weightedIdeal x w a := hz
    exact weightedIdeal_antitone x w (by omega) (Ideal.mul_mem_right _ _ hz')

end StabDown

def WeightedOrderValuationExists : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (A : Subalgebra k L), A.FG → (∀ z : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) →
    ∀ (P : Ideal A), P.IsMaximal →
    ∀ (O : Subalgebra k L), (O : Set L) = localizationSet k A P → ∀ [IsRegularLocalRing O],
    ∀ (m : ℕ) (x : Fin (m + 1 + 1) → O), Ideal.span (Set.range x) = maximalIdeal O →
    ringKrullDim O = (m + 1 + 1 : ℕ) → ∀ N : ℕ, 1 ≤ N →
    ∃ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ ∧ ValuationDominates μ (O : Set L) ∧
      μ (x 0 : L) = ((N : ℤ) : WithTop ℤ) ∧
      ∀ θ : Derivation k L L, (∀ a ∈ O, θ a ∈ O) → (∃ z ∈ O, θ (x 0 : L) = (x 0 : L) * z) →
        ∀ f : L, μ f ≤ μ (θ f) + 1

theorem weightedOrderValuationExists : WeightedOrderValuationExists.{u} := by
  intro k L _ _ _ _ A hAfg hAfrac P hP O hO hreg m x hspan hdimO N hN
  have hAO : ∀ a ∈ A, a ∈ O := fun a ha => by
    have : a ∈ (O : Set L) := by
      rw [hO]
      exact ⟨⟨a, ha⟩, 1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
    exact this
  have : IsFractionRing O L := IsFractionRing.of_field O L (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hAfrac z
    exact ⟨⟨a, hAO a ha⟩, ⟨b, hAO b hb⟩, rfl⟩)
  have : Infinite k := CharZero.infinite k
  have hinf : Infinite (ResidueField O) :=
    Infinite.of_injective (algebraMap k (ResidueField O)) (algebraMap k (ResidueField O)).injective
  obtain ⟨n, hdimO', htr⟩ := krullDimClosedPointEqTrdeg k L A hAfg hAfrac P hP O hO hreg
  have hn : n = m + 1 + 1 := by
    rw [hdimO] at hdimO'
    exact_mod_cast hdimO'.symm
  subst hn
  let w : Fin (m + 1 + 1) → ℕ := fun i => if i = 0 then N else 1
  have hw : ∀ i, 0 < w i := by intro i; simp only [w]; split_ifs <;> omega
  have hwq : WeightedGradedIsPolynomial x w := regularParamsWeightedGradedIsPolynomial O (m + 1 + 1) x hspan hdimO hinf w hw
  obtain ⟨μ, hμ⟩ := weightedOrderIsValuation O L (m + 1 + 1) x w hspan hw hwq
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
  have hxval : ∀ i, μ (algebraMap O L (x i)) = (((w i : ℕ) : ℤ) : WithTop ℤ) := by
    intro i
    refine hexact (x i) (w i) (param_mem_weightedIdeal_weight x w i) (fun hx => ?_)
    have hc := hwq (w i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X _ _ _)
      (by rwa [MvPolynomial.eval_X]) (Finsupp.single i 1)
    rw [MvPolynomial.coeff_X, if_pos rfl] at hc
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 hc)
  have hw1 : w 1 = 1 := by simp [w]
  have hw0 : w 0 = N := by simp [w]
  have hg1 : μ (algebraMap O L (x 1)) = ((1 : ℤ) : WithTop ℤ) := by rw [hxval, hw1]; rfl
  have hsurj : ∀ z : ℤ, ∃ f : L, μ f = (z : WithTop ℤ) := by
    intro z
    refine ⟨(algebraMap O L (x 1)) ^ z, ?_⟩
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
  have hcard : Cardinal.mk s = ((m + 1 + 1 : ℕ) : Cardinal) := by rw [hs.cardinalMk_eq_trdeg, htr]
  obtain ⟨es⟩ := Cardinal.mk_eq_nat_iff.1 hcard
  have hb : IsTranscendenceBasis k ((Subtype.val : s → L) ∘ es.symm) := hs.comp_equiv es.symm
  have hFG : (⊤ : IntermediateField k L).FG := by
    obtain ⟨t, ht⟩ := hAfg
    refine ⟨t, eq_top_iff.2 (fun z _ => ?_)⟩
    obtain ⟨a, ha, b, hb', -, rfl⟩ := hAfrac z
    have hle := IntermediateField.algebra_adjoin_le_adjoin k (t : Set L)
    rw [ht] at hle
    exact div_mem (hle ha) (hle hb')
  have hy := weightedResiduesAlgIndependent k O L (m + 1) x w hspan hw hwq μ hμ 1
  have hdiv : IsDivisorial k μ := Curves.GlobalStep.divisorialOfIntValueGroupResidueTrdeg k L hFG (m + 1) _ hb μ htriv hsurj _ hy
  refine ⟨μ, hdiv, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z = algebraMap O L ⟨z, hz⟩ := rfl
    refine ⟨hz' ▸ hV0 ⟨z, hz⟩, ?_⟩
    rw [hz', withTopInt_pos_iff_one_le, ← hμ, weightedIdeal_one_eq_maximalIdeal x w hspan hw]
    exact (isNonunitIn_localSubalgebra_iff_mem_maximalIdeal O ⟨z, hz⟩).symm
  · have := hxval 0
    rw [hw0] at this
    exact this
  · intro θ hθO hθs f
    obtain ⟨z, hzO, hθz⟩ := hθs
    let θO : O → O := fun a => ⟨θ a, hθO a a.2⟩
    have hθc : ∀ a : O, ((θO a : O) : L) = θ a := fun a => rfl
    have hθadd : ∀ a b, θO (a + b) = θO a + θO b := fun a b => Subtype.ext (by simp [θO])
    have hθmul : ∀ a b, θO (a * b) = a * θO b + b * θO a := fun a b =>
      Subtype.ext (by simp [θO, Derivation.leibniz, smul_eq_mul])
    have hx : ∀ i, θO (x i) ∈ weightedIdeal x w (w i - 1) := by
      intro i
      by_cases hi : i = 0
      · subst hi
        have : θO (x 0) = x 0 * ⟨z, hzO⟩ := Subtype.ext (by simp [θO, hθz])
        rw [this]
        exact weightedIdeal_antitone x w (Nat.sub_le _ _) (Ideal.mul_mem_right _ _ (param_mem_weightedIdeal_weight x w 0))
      · have : w i - 1 = 0 := by simp [w, hi]
        rw [this, weightedIdeal_zero]; trivial
    have hsd := derivation_mem_Iw_pred hθadd hθmul hx

    have hO1 : ∀ a : O, a ≠ 0 → ∃ e : ℕ, μ (algebraMap O L a) = (((e : ℕ) : ℤ) : WithTop ℤ) ∧
        ((((e : ℤ) - 1 : ℤ)) : WithTop ℤ) ≤ μ (θ (algebraMap O L a)) := by
      intro a ha
      obtain ⟨e, he⟩ := hfin a ha
      refine ⟨e, he, ?_⟩
      have h1 : a ∈ weightedIdeal x w e := (hμ a e).2 (le_of_eq he.symm)
      have h2 := (hμ (θO a) (e - 1)).1 (hsd e a h1)
      have h3 : (((e : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ (((e - 1 : ℕ) : ℤ) : WithTop ℤ) := by
        exact_mod_cast (show (e : ℤ) - 1 ≤ ((e - 1 : ℕ) : ℤ) by omega)
      exact le_trans h3 h2
    obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := O) f
    have hbne : b ≠ 0 := nonZeroDivisors.ne_zero hb0
    by_cases hane : a = 0
    · subst hane; simp
    obtain ⟨ea, hea, hda⟩ := hO1 a hane
    obtain ⟨eb, heb, hdb⟩ := hO1 b hbne
    set A' := algebraMap O L a
    set B' := algebraMap O L b
    have hval : μ (A' / B') = (((ea : ℤ) - eb : ℤ) : WithTop ℤ) := by
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hea, heb,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
      congr 1
    have hsub : ((((ea : ℤ) + eb - 1 : ℤ)) : WithTop ℤ) ≤ μ (B' • θ A' - A' • θ B') := by
      refine le_trans (le_min ?_ ?_) (AddValuation.map_sub μ _ _)
      · rw [smul_eq_mul, AddValuation.map_mul, heb]
        calc ((((ea : ℤ) + eb - 1 : ℤ)) : WithTop ℤ) = ((eb : ℤ) : WithTop ℤ) + (((ea : ℤ) - 1 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; congr 1; ring
          _ ≤ _ := add_le_add le_rfl hda
      · rw [smul_eq_mul, AddValuation.map_mul, hea]
        calc ((((ea : ℤ) + eb - 1 : ℤ)) : WithTop ℤ) = ((ea : ℤ) : WithTop ℤ) + (((eb : ℤ) - 1 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; congr 1; ring
          _ ≤ _ := add_le_add le_rfl hdb
    have hθf : ((((ea : ℤ) - eb - 1 : ℤ)) : WithTop ℤ) ≤ μ (θ (A' / B')) := by
      rw [Derivation.leibniz_div, smul_eq_mul, AddValuation.map_mul, AddValuation.map_pow,
        AddValuation.map_inv, heb]
      calc ((((ea : ℤ) - eb - 1 : ℤ)) : WithTop ℤ)
          = 2 • (-(((eb : ℤ)) : WithTop ℤ)) + ((((ea : ℤ) + eb - 1 : ℤ)) : WithTop ℤ) := by
            rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_nsmul, ← WithTop.coe_add]
            congr 1; rw [smul_neg, nsmul_eq_mul]; push_cast; ring
        _ ≤ _ := add_le_add le_rfl hsub
    rw [hval]
    calc (((ea : ℤ) - eb : ℤ) : WithTop ℤ) = ((((ea : ℤ) - eb - 1 : ℤ)) : WithTop ℤ) + 1 := by
          rw [← WithTop.coe_one, ← WithTop.coe_add]; congr 1; ring
      _ ≤ μ (θ (A' / B')) + 1 := add_le_add hθf le_rfl

end Foliation.AllRanks.Local.GoodLocus
