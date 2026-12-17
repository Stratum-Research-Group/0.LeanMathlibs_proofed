import Foliation.Curves.GlobalStep.KummerChartFractionField
import Foliation.Curves.GlobalStep.PhiNonnegOnNormalisation
import Foliation.Curves.GlobalStep.LocalDerivationAlgebra

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem addValuation_prod_eq_zero (μ : AddValuation L (WithTop ℤ)) (s : Finset ℕ) (f : ℕ → L) (h : ∀ j ∈ s, μ (f j) = 0) :
    μ (∏ j ∈ s, f j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, AddValuation.map_mul, h j (Finset.mem_insert_self j s),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), zero_add]

theorem addValuation_div_eq_zero (μ : AddValuation L (WithTop ℤ)) {x y : L} (hy : y ≠ 0) (h : μ x = μ y) : μ (x / y) = 0 := by
  obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero μ hy
  rw [div_eq_mul_inv, AddValuation.map_mul, h, hb, val_inv_eq_neg_intCast μ hb, ← WithTop.coe_add]; simp

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem addValuation_inequality_localEquation_nbl_bracketInvariantIdeal (hCE : DivisorValuationExtendsToChart.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u})
    (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m)
    (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a : IdealSheaf k K} (ha : IsCosupportedInNonGoodLocus D X V a) {aK : ℕ → IdealSheaf k K}
    (hB : IsBracketPowerFamily D X W V m a aK) (k₀ : ℕ)
    (hk0 : ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L),
        ch.m = m → ∀ (r' : ℕ) (f : Fin r' → K), IsGeneratedOn ch.A a (Set.range f) → ch.derivativeIdeal f (k₀ + 1) = ch.derivativeIdeal f k₀)
    {E R1 : Subalgebra k K} (hE : IsPrimeDivisorPoint (normalizedBlowup W (extendByClosure V (bracketInvariantIdeal aK k₀))) E) (hEV : E ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀))
    (hEloc : IsLocalSubalgebra E) (hEZ : ∃ R₀ ∈ X, Dominates E R₀ ∧ ¬ InLogCanonicalLocus k D R₀) (hR1 : R1 ∈ V) (hdom : Dominates E R1)
    {G : K} (hGe : IsDeltaLocalEquation D X W m R1 G) (e : ℕ → K) (n : K)
    (he : ∀ j ≤ k₀, e j ≠ 0 ∧ spanIn E (aK j R1) = spanIn E {e j}) (hn0 : n ≠ 0)
    (hn : spanIn E (bracketSumProdErase aK k₀ R1) = spanIn E {n})
    {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) {OX : Subalgebra k K} (hOX : OX ∈ X)
    (hdOX : ValuationDominates ν (OX : Set K)) {l : K} (hl : IsLocalGeneratorAt k D OX l) (f : K) (hf : f ≠ 0) :
    m • ν f + ν (G * n / ∏ j ∈ Finset.range (k₀ + 1), e j) ≤ m • ν (l * D f) := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have I := ChartProperties.integralClosureAxioms k
  have hcZ := (isCosupportedInNonGoodLocus_bracketInvariantIdeal_isCosupportedIn hV ha hB k₀).1
  obtain ⟨hpiZ, hpiP⟩ := nonGoodIdealPullback_isCosupportedInNonGoodLocus_principal hX hW hV
  obtain ⟨L, _, _, _, _, ch, i₀, hm', hR1A, hpi⟩ := exists_kummerChart_generating_of_mem hEx hSp hX hW hV hm hG hpiZ hpiP hR1
  subst hm'
  set fπ := ch.T i₀ with hfπdef
  have hfπA : fπ ∈ ch.A := kummerChart_T_mem_chart hV hpiZ ch i₀ hpi
  have hfπ0 : fπ ≠ 0 := ch.T_ne_zero i₀
  obtain ⟨r, f', hf', i0, hfi0⟩ := exists_finite_isGeneratedOn_ne_zero ha.1 ch.isChart ch.spec_subset
  have hAR1 : ch.A ≤ R1 := chart_le_of_mem_spec hR1A
  have hAE : ch.A ≤ E := hAR1.trans hdom.1
  obtain ⟨hA'FG, μ, N, hN, hμν, hμA', hcent⟩ := hCE k K D X W V hX hW hV (bracketInvariantIdeal aK k₀) hcZ L ch E hE hEV hAE ν hν
  have hδ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation h1 hX hW hV ch
  have hGch := kummerChart_localEquation_ne_zero ch
  have hg0 := kummerChart_equationRoot_ne_zero ch

  have hkν := val_algebraMap_base_eq_zero_of_isNormalizedValuationOf hν
  have hkμ : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0 := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply k K L, hμν, hkν c hc, nsmul_zero]
  set Oμ := nonnegSubalgebraOfAddValuation μ hkμ with hOμ
  have hOμv : IsValuationSubalgebra Oμ := mem_or_inv_mem_nonnegSubalgebraOfAddValuation μ hkμ
  have hA'O : ch.A' ≤ Oμ := fun x hx => hμA' x hx
  have hEO : imageInExtension (L := L) E ≤ Oμ := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_imageInExtension.1 hy
    show 0 ≤ μ (algebraMap K L x)
    rw [hμν]; exact nsmul_nonneg ((mem_iff_val_nonneg hν x).1 hx) N

  set S : ℕ → Set L := fun j => iterateGenerators ch.δ (fun i => algebraMap K L (f' i)) j with hSdef
  have hSA' : ∀ j, S j ⊆ ch.A' := by
    rintro j _ ⟨j', -, i, rfl⟩; exact derivation_iterate_mem' hδ j' (kummerChart_algebraMap_mem_integralClosure' ch (hf'.1 ⟨i, rfl⟩))
  have hSfin : ∀ j, (S j).Finite := by
    intro j
    have : S j ⊆ (fun p : Fin (j + 1) × Fin r => (⇑ch.δ)^[(p.1 : ℕ)] (algebraMap K L (f' p.2))) '' Set.univ := by
      rintro y ⟨j', hj', i, rfl⟩; exact ⟨(⟨j', Nat.lt_succ_of_le hj'⟩, i), trivial, rfl⟩
    exact (Set.finite_univ.image _).subset this
  have hS0 : ∀ j, algebraMap K L (f' i0) ∈ S j := fun j => ⟨0, Nat.zero_le _, i0, rfl⟩
  have hf0L : algebraMap K L (f' i0) ≠ 0 := (map_ne_zero _).2 hfi0
  have hee : ∀ j, ∃ s ∈ S j, s ≠ 0 ∧ ∀ z ∈ Submodule.span Oμ (S j), ∃ c ∈ Oμ, z = c * s := by
    intro j
    obtain ⟨s, hs, hmin⟩ := isValuationSubalgebra_exists_min_generator hOμv (hSfin j) ⟨_, hS0 j⟩
    refine ⟨s, hs, ?_, hmin⟩
    rintro rfl
    obtain ⟨c, -, hc⟩ := hmin _ (Submodule.subset_span (hS0 j))
    rw [mul_zero] at hc; exact hf0L hc
  choose ee hee hee0 heemin using hee
  set eP : ℕ → L := fun j => if j ≤ k₀ then ee j else ee k₀ with heP
  have heP_le : ∀ j ≤ k₀, eP j = ee j := fun j hj => by simp only [heP, if_pos hj]
  have heP_k : eP (k₀ + 1) = eP k₀ := by simp only [heP, if_neg (Nat.not_succ_le_self k₀), if_pos le_rfl]
  have heP0 : ∀ j, eP j ≠ 0 := fun j => by simp only [heP]; split_ifs <;> exact hee0 _

  set ρ : ℕ → L := fun j => eP (j + 1) / eP j with hρ
  clear_value ρ
  have hρfin : (ρ '' (Finset.range (k₀ + 1) : Set ℕ)).Finite := (Finset.finite_toSet _).image _
  obtain ⟨_, ⟨ls, hls, rfl⟩, hlmin⟩ := isValuationSubalgebra_exists_min_generator hOμv hρfin ⟨ρ 0, 0, by simp, rfl⟩
  have hls' : ls ≤ k₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hls)
  have hρ0 : ∀ j, ρ j ≠ 0 := fun j => by rw [hρ]; exact div_ne_zero (heP0 _) (heP0 _)
  have hdl : ∀ j ≤ k₀, ρ j / ρ ls ∈ Oμ := by
    intro j hj
    obtain ⟨d, hd, hde⟩ := hlmin _ (Submodule.subset_span ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), rfl⟩)
    rw [hde, mul_div_cancel_right₀ _ (hρ0 ls)]; exact hd
  set lam := eP ls / eP (ls + 1) with hlam

  set aI : ℕ → Ideal ch.A' := fun j => ch.derivativeIdeal f' j with haI
  have haIspan : ∀ j, ∀ x ∈ aI j, (x : L) ∈ Submodule.span ch.A' (S j) := by
    intro j x hx
    refine Submodule.span_mono ?_ (mem_span_of_mem_ideal_span hx)
    rintro _ ⟨z, ⟨j', hj', i, hz⟩, rfl⟩; exact ⟨j', hj', i, hz⟩
  have hSaI : ∀ j, ∀ s ∈ S j, ∃ y ∈ aI j, (y : L) = s := by
    rintro j s ⟨j', hj', i, rfl⟩
    exact ⟨⟨_, hSA' j ⟨j', hj', i, rfl⟩⟩, Ideal.subset_span ⟨j', hj', i, rfl⟩, rfl⟩
  have hstep' : ∀ j, ∀ x ∈ aI j, ∃ z ∈ aI (j + 1), (z : L) = ch.δ x := by
    intro j x hx
    exact exists_mem_ideal_of_mem_span _ (hSaI (j + 1)) (derivation_mem_span_iterateGenerators_succ hδ _ j (haIspan j x hx))
  have hk0' : aI (k₀ + 1) = aI k₀ := hk0 L ch rfl r f' hf'
  have pc := (quotientChartScaledDerivationStable.{u}) k L ch.A' ch.δ hδ k₀ aI eP (fun j _ x hx => hstep' j x hx)
    (fun x hx => by obtain ⟨z, hz, hze⟩ := hstep' k₀ x hx; rw [hk0'] at hz; exact ⟨z, hz, hze⟩)
    (fun j hj => by obtain ⟨y, hy, hye⟩ := hSaI j (ee j) (hee j); exact ⟨y, hy, by rw [hye, heP_le j hj]⟩)
    (fun j _ => heP0 j) heP_k ls hls'
  simp only at pc
  obtain ⟨hlamBq, hθBq, -⟩ := pc
  set Bq : Subalgebra k L := Algebra.adjoin k ((ch.A' : Set L) ∪
    {y | ∃ j ≤ k₀, ∃ x ∈ aI j, y = (x : L) / eP j} ∪ {y | ∃ j ≤ k₀, y = lam * eP (j + 1) / eP j}) with hBq
  have hA'Bq : ch.A' ≤ Bq := fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl hx))
  have hqBq : ∀ j ≤ k₀, ∀ s ∈ S j, s / ee j ∈ Bq := by
    intro j hj s hs
    obtain ⟨y, hy, hye⟩ := hSaI j s hs
    exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, hj, y, hy, by rw [hye, heP_le j hj]⟩))
  have hrBq : ∀ j ≤ k₀, ρ j / ρ ls ∈ Bq := by
    intro j hj
    have : ρ j / ρ ls = lam * eP (j + 1) / eP j := by
      simp only [hρ, hlam]; field_simp [heP0 j, heP0 (j + 1), heP0 ls, heP0 (ls + 1)]
    rw [this]; exact Algebra.subset_adjoin (Or.inr ⟨j, hj, rfl⟩)

  have hBqO : Bq ≤ Oμ := by
    refine Algebra.adjoin_le ?_
    rintro y ((hy | ⟨j, hj, x, hx, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact hA'O hy
    · obtain ⟨c, hc, hce⟩ := heemin j _ (span_mono_of_le_subalgebra hA'O (haIspan j x hx))
      rw [hce, heP_le j hj, mul_div_cancel_right₀ _ (hee0 j)]; exact hc
    · have : lam * eP (j + 1) / eP j = ρ j / ρ ls := by
        simp only [hρ, hlam]; field_simp [heP0 j, heP0 (j + 1), heP0 ls, heP0 (ls + 1)]
      rw [this]; exact hdl j hj

  have hBqFG : Bq.FG := by
    obtain ⟨s0, hs0⟩ := hA'FG
    set T1 : Set L := (s0 : Set L) ∪ (⋃ j ∈ Finset.range (k₀ + 1), (fun s => s / ee j) '' S j) ∪
      (fun j => lam * eP (j + 1) / eP j) '' (Finset.range (k₀ + 1) : Set ℕ) with hT1
    have hT1fin : T1.Finite :=
      ((Finset.finite_toSet s0).union (Set.Finite.biUnion (Finset.finite_toSet _) (fun j _ => (hSfin j).image _))).union
        ((Finset.finite_toSet _).image _)
    have hA'T : ch.A' ≤ Algebra.adjoin k T1 := by
      rw [← hs0]; exact Algebra.adjoin_mono (fun x hx => Or.inl (Or.inl hx))
    have heq : Algebra.adjoin k T1 = Bq := by
      apply le_antisymm
      · refine Algebra.adjoin_le ?_
        rintro y ((hy | hy) | ⟨j, hj, rfl⟩)
        · exact hA'Bq (hs0 ▸ Algebra.subset_adjoin hy)
        · simp only [Set.mem_iUnion] at hy
          obtain ⟨j, hj, s, hs, rfl⟩ := hy
          exact hqBq j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) s hs
        · exact Algebra.subset_adjoin (Or.inr ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), rfl⟩)
      · refine Algebra.adjoin_le ?_
        rintro y ((hy | ⟨j, hj, x, hx, rfl⟩) | ⟨j, hj, rfl⟩)
        · exact hA'T hy
        · have hxs := haIspan j x hx
          rw [heP_le j hj]
          refine Submodule.span_induction (p := fun z _ => z / ee j ∈ Algebra.adjoin k T1) (fun z hz => ?_)
            (by rw [zero_div]; exact Subalgebra.zero_mem _) (fun z w _ _ hz hw => by rw [add_div]; exact Subalgebra.add_mem _ hz hw)
            (fun b z _ hz => ?_) hxs
          · exact Algebra.subset_adjoin (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), z, hz, rfl⟩)))
          · rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact Subalgebra.mul_mem _ (hA'T b.2) hz
        · exact Algebra.subset_adjoin (Or.inr ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), rfl⟩)
    exact ⟨hT1fin.toFinset, by rw [hT1fin.coe_toFinset, heq]⟩
  have hBqfrac : ∀ x : L, ∃ a ∈ Bq, ∃ b ∈ Bq, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a', ha', b', hb', hb0, rfl⟩ := exists_div_eq_of_kummerChart ch x
    exact ⟨a', hA'Bq ha', b', hA'Bq hb', hb0, rfl⟩

  have hfπL0 : algebraMap K L fπ ≠ 0 := (map_ne_zero _).2 hfπ0
  have hfπBq : algebraMap K L fπ ∈ Bq := hA'Bq (kummerChart_algebraMap_mem_integralClosure' ch hfπA)
  have hθBq' : ∀ b ∈ Bq, (lam • ch.δ) b ∈ Bq := by
    intro b hb; rw [Derivation.smul_apply, smul_eq_mul]; exact hθBq b hb
  have hdlog := kummerChart_logDeriv_mem h1 hX hW hV ch hpiZ hfπ0 hfπA hpi
  have hθfπ : ∃ c ∈ Bq, (lam • ch.δ) (algebraMap K L fπ) = algebraMap K L fπ * c := by
    refine ⟨lam * (ch.δ (algebraMap K L fπ) / algebraMap K L fπ), Bq.mul_mem hlamBq (hA'Bq hdlog), ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul]; field_simp

  set A'' : Subalgebra k L := (integralClosure Bq L).restrictScalars k with hA''def
  have hA'' : (A'' : Set L) = {x | IsIntegral Bq x} := by
    ext x; simp only [hA''def, Subalgebra.coe_restrictScalars, SetLike.mem_coe, mem_integralClosure_iff,
      Set.mem_ofPred_eq]

  have hε : ∀ j, ∃ ε ∈ ch.derivativePowSet f' j, algebraMap K L ε = ee j ^ ch.m := by
    intro j
    obtain ⟨j', hj', i, hi⟩ := hee j
    refine ⟨_, ⟨j', hj', i, algebraMap_scaledIterate_pow D ch.l ch.G ch.m ch.m_pos ch.g ch.g_pow hGch ch.δ ch.δ_eq (f' i) j'⟩,
      by rw [algebraMap_scaledIterate_pow D ch.l ch.G ch.m ch.m_pos ch.g ch.g_pow hGch ch.δ ch.δ_eq (f' i) j', hi]⟩
  choose ε hεmp hεe using hε
  have hε0 : ∀ j, ε j ≠ 0 := fun j h0 => by
    have := hεe j; rw [h0, map_zero] at this; exact pow_ne_zero _ (hee0 j) this.symm
  have hfA' : ∀ i, f' i ∈ ch.A := fun i => hf'.1 ⟨i, rfl⟩
  have hεA : ∀ j, ε j ∈ ch.A := fun j => derivativePowSet_subset_chart h1 hX hW hV ch f' hfA' j (hεmp j)
  have haKch : ∀ j, ∀ R ∈ spec ch.A, aK j R = Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (ch.derivativePowSet f' j)) :=
    fun j R hR => ((hB j).2.2 L ch rfl r f' hf').1 R hR
  have hεaK : ∀ j, ∀ R ∈ spec ch.A, ε j ∈ aK j R := by
    intro j R hR; rw [haKch j R hR, I.span.2.1]; exact I.span.2.2.1 (Submodule.subset_span (hεmp j))

  set β : ℕ → L := fun j => ee j ^ ch.m with hβ
  have hdivO : ∀ O : Subalgebra k L, IsValuationSubalgebra O → Bq ≤ O → ∀ R ∈ spec ch.A, R ≤ contractToBase (K := K) O →
      ∀ j ≤ k₀, IsCommonDivisorIn O (aK j R) (β j) := by
    intro O hO hBO R hR hRO j hj y hy
    rw [haKch j R hR, I.span.2.1] at hy
    have hy' := (I.val.1 hy) _ (isValuationSubalgebra_contractToBase hO) hRO
    refine isCommonDivisorIn_spanIn (imageInExtension_contractToBase_le O) (fun z hz => ?_) y hy'
    obtain ⟨j', hj', i, hz⟩ := hz
    have hs : (⇑ch.δ)^[j'] (algebraMap K L (f' i)) ∈ S j := ⟨j', hj', i, rfl⟩
    refine ⟨((⇑ch.δ)^[j'] (algebraMap K L (f' i)) / ee j) ^ ch.m, O.pow_mem (hBO (hqBq j hj _ hs)) _, ?_⟩
    rw [hz, div_pow, hβ]; field_simp [hee0 j]
  have hBβ : ∀ l ≤ k₀, (if l + 1 = k₀ + 1 then β k₀ else β (l + 1)) = ρ l ^ ch.m * β l := by
    intro l hl
    have h2 : eP (l + 1) = ρ l * eP l := by simp only [hρ]; field_simp [heP0 l]
    have h3 : (if l + 1 = k₀ + 1 then β k₀ else β (l + 1)) = eP (l + 1) ^ ch.m := by
      simp only [heP, hβ]
      split_ifs with h4 h5 <;> first | rfl | omega
    rw [h3, h2, mul_pow, hβ]; simp only [heP, if_pos hl]
  set γ : L := (if ls + 1 = k₀ + 1 then β k₀ else β (ls + 1)) * ∏ j ∈ (Finset.range (k₀ + 1)).erase ls, β j with hγ
  have hγprod : ∀ l ≤ k₀, (if l + 1 = k₀ + 1 then β k₀ else β (l + 1)) * ∏ j ∈ (Finset.range (k₀ + 1)).erase l, β j =
      ρ l ^ ch.m * ∏ j ∈ Finset.range (k₀ + 1), β j := by
    intro l hl
    rw [hBβ l hl, mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_iff.2 hl))]
  have hγO : ∀ O : Subalgebra k L, Bq ≤ O → ∀ l ≤ k₀, ∃ d ∈ O,
      (if l + 1 = k₀ + 1 then β k₀ else β (l + 1)) * ∏ j ∈ (Finset.range (k₀ + 1)).erase l, β j = d * γ := by
    intro O hBO l hl
    refine ⟨(ρ l / ρ ls) ^ ch.m, O.pow_mem (hBO (hrBq l hl)) _, ?_⟩
    rw [hγprod l hl, hγ, hγprod ls hls', div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hρ0 ls))]

  set ec : K := (∏ j ∈ Finset.range (k₀ + 1), ε j) *
    ((if ls + 1 = k₀ + 1 then ε k₀ else ε (ls + 1)) * ∏ j ∈ (Finset.range (k₀ + 1)).erase ls, ε j) with hec
  have hecmap : algebraMap K L ec = (∏ j ∈ Finset.range (k₀ + 1), β j) * γ := by
    rw [hec, hγ, map_mul, map_mul, map_prod, map_prod, apply_ite (algebraMap K L)]
    simp only [hεe, hβ]
  have hec0 : ec ≠ 0 := by
    have : algebraMap K L ec ≠ 0 := by
      rw [hecmap, hγ]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ (hee0 j)))
        (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ (hee0 j))))
      split_ifs <;> exact pow_ne_zero _ (hee0 _)
    exact fun h => this (by rw [h, map_zero])
  have hecsec : ec ∈ sections ch.A (bracketInvariantIdeal aK k₀) := by
    refine ⟨?_, fun R hR => mem_bracketInvariantIdeal aK k₀ ε (fun j _ => hεaK j R hR) hls'⟩
    refine ch.A.mul_mem (ch.A.prod_mem (fun j _ => hεA j)) (ch.A.mul_mem ?_ (ch.A.prod_mem (fun j _ => hεA j)))
    split_ifs <;> exact hεA _
  have hcond : ∀ x ∈ sections ch.A (bracketInvariantIdeal aK k₀), IsIntegral Bq (algebraMap K L x / algebraMap K L ec) := by
    intro x hx
    rw [hb.normal_val]
    intro O hO hBO
    have hAO : ch.A ≤ contractToBase (K := K) O := fun y hy => hBO (hA'Bq (kummerChart_algebraMap_mem_integralClosure' ch hy))
    obtain ⟨R, ⟨hRsp, hRdom⟩, -⟩ := hb.centre (hb.val (isValuationSubalgebra_contractToBase (K := K) hO)).1 hAO
    have hdiv := isCommonDivisorIn_bracketInvariantIdeal (le_trans (imageInExtension_mono hRdom.1) (imageInExtension_contractToBase_le O)) aK k₀ β
      (hdivO O hO hBO R hRsp hRdom.1) (hγO O hBO)
    obtain ⟨c, hc, hce⟩ := hdiv x (hx.2 R hRsp)
    rw [hce, ← hecmap, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hec0)]; exact hc
  obtain ⟨P, hP, hPh, hPmem, hPnorm⟩ := hcent Bq hA'Bq (fun x hx => hBqO hx) ⟨ec, hecsec, hec0, hcond⟩ A'' hA''

  have hfπE : fπ ∈ nonUnits E := nonGoodIdealPullback_subset_nonUnits hX hEloc hEZ hdom (by rw [hpi R1 hR1A]; exact Submodule.subset_span rfl)
  obtain ⟨aπ, haπ, haπ0⟩ := exists_pos_of_mem_nonUnits hν hfπE hfπ0
  have hPfπ : ∀ x : A'', (x : L) = algebraMap K L fπ → x ∈ P := by
    intro x hx
    rw [hPmem x, hx, hμν, haπ, nsmul_intCast_eq_mul]
    exact_mod_cast (by positivity : (0 : ℤ) < N * aπ)

  have hL3 := derivationOrderNonnegAtHeightOnePrimes k L Bq hBqFG hBqfrac (algebraMap K L fπ) hfπBq hfπL0 (lam • ch.δ) hθBq' hθfπ A'' hA'' P hP hPh
    hPfπ μ hPnorm

  have hR1W : R1 ∈ W := hV.1.1 hR1
  obtain ⟨R₀, hR₀, hdR₀⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hR1W
  have hEOX : Dominates E OX := dominates_of_valuationDominates hν hdOX
  have hR₀OX : R₀ = OX := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hR₀ hOX hEloc (dominates_trans' hdom hdR₀) hEOX
  have hgch : IsLocalGeneratorAt k D OX ch.l := hR₀OX ▸ ch.isGeneratorAt R1 hR1A R₀ hR₀ hdR₀
  obtain ⟨c1, hc1, hc1e⟩ := hgch.2 l hl.1
  obtain ⟨c2, hc2, hc2e⟩ := hl.2 ch.l hgch.1
  have hνc1 : 0 ≤ ν c1 := (hdOX c1 hc1).1
  have hνc2 : 0 ≤ ν c2 := (hdOX c2 hc2).1
  have hνl : ν (l * D f) = ν (ch.l * D f) := by
    apply le_antisymm
    · calc ν (l * D f) ≤ ν c2 + ν (l * D f) := le_add_of_nonneg_left hνc2
        _ = ν (ch.l * D f) := by rw [← AddValuation.map_mul, hc2e, mul_assoc]
    · calc ν (ch.l * D f) ≤ ν c1 + ν (ch.l * D f) := le_add_of_nonneg_left hνc1
        _ = ν (l * D f) := by rw [← AddValuation.map_mul, hc1e, mul_assoc]
  rw [hνl]
  by_cases hD0 : ch.l * D f = 0
  · rw [hD0, AddValuation.map_zero, nsmul_top_of_pos hm]; exact le_top

  have hν0 : ∀ x : K, x ∈ E → x⁻¹ ∈ E → x ≠ 0 → ν x = 0 := by
    intro x hx hxi hx0
    obtain ⟨a1, ha1⟩ := exists_int_val_eq_of_ne_zero ν hx0
    have h1 := (mem_iff_val_nonneg hν x).1 hx
    have h2 := (mem_iff_val_nonneg hν _).1 hxi
    rw [ha1] at h1; rw [val_inv_eq_neg_intCast ν ha1] at h2
    have : (0 : ℤ) ≤ a1 := by exact_mod_cast h1
    have : (0 : ℤ) ≤ -a1 := by exact_mod_cast h2
    rw [ha1]; exact_mod_cast (by omega : a1 = 0)
  have hEdown : R1 ≤ contractToBase (K := K) Oμ := fun x hx => hEO (mem_imageInExtension.2 ⟨x, hdom.1 hx, rfl⟩)
  have hR1O : imageInExtension (L := L) R1 ≤ Oμ := le_trans (imageInExtension_mono hdom.1) hEO
  obtain ⟨hGu1, hGu2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW hm hR1W hGe (ch.isDeltaLocalEquation R1 hR1A)
  have hμG : μ (algebraMap K L (G / ch.G)) = 0 := by
    rw [hμν, hν0 _ (hdom.1 hGu1) (by rw [inv_div]; exact hdom.1 hGu2) (div_ne_zero hGe.1 hGch), nsmul_zero]
  have hμO : ∀ x ∈ Oμ, 0 ≤ μ x := fun x hx => hx
  have hγ0 : γ ≠ 0 := by
    rw [hγ, hγprod ls hls']
    exact mul_ne_zero (pow_ne_zero _ (hρ0 ls)) (Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ (hee0 j)))
  have hdivnnμ : IsCommonDivisorIn Oμ (bracketSumProdErase aK k₀ R1) γ :=
    isCommonDivisorIn_bracketSumProdErase hR1O aK k₀ β (hdivO Oμ hOμv hBqO R1 hR1A hEdown) (hγO Oμ hBqO)
  have hμn : μ (algebraMap K L n) = μ γ := by
    apply le_antisymm
    · set εn := (if ls + 1 = k₀ + 1 then ε k₀ else ε (ls + 1)) * ∏ j ∈ (Finset.range (k₀ + 1)).erase ls, ε j
      have hεn := mem_bracketSumProdErase aK k₀ ε (fun j _ => hεaK j R1 hR1A) hls'
      have h2 : εn ∈ spanIn E {n} := by rw [← hn]; exact Submodule.subset_span hεn
      obtain ⟨ρn, hρn⟩ := Submodule.mem_span_singleton.1 h2
      rw [Subalgebra.smul_def, smul_eq_mul] at hρn
      have hmap : algebraMap K L εn = γ := by
        simp only [εn, hγ, map_mul, map_prod, apply_ite (algebraMap K L), hεe, hβ]
      rw [← hmap, ← hρn, map_mul]
      exact addValuation_le_of_eq_mul (hEO (mem_imageInExtension.2 ⟨ρn, ρn.2, rfl⟩)) rfl
    · obtain ⟨c, hc, hce⟩ := isCommonDivisorIn_spanIn hEO hdivnnμ n (by rw [hn]; exact Submodule.subset_span rfl)
      exact addValuation_le_of_eq_mul (hμO c hc) hce
  have hμe : ∀ j ≤ k₀, μ (algebraMap K L (e j)) = μ (β j) := by
    intro j hj
    apply le_antisymm
    · have h2 : ε j ∈ spanIn E {e j} := by rw [← (he j hj).2]; exact Submodule.subset_span (hεaK j R1 hR1A)
      obtain ⟨ρe, hρe⟩ := Submodule.mem_span_singleton.1 h2
      rw [Subalgebra.smul_def, smul_eq_mul] at hρe
      have : β j = algebraMap K L (ρe : K) * algebraMap K L (e j) := by
        rw [hβ]; simp only; rw [← hεe, ← hρe, map_mul]
      rw [this]
      exact addValuation_le_of_eq_mul (hEO (mem_imageInExtension.2 ⟨ρe, ρe.2, rfl⟩)) rfl
    · obtain ⟨c, hc, hce⟩ := isCommonDivisorIn_spanIn hEO (hdivO Oμ hOμv hBqO R1 hR1A hEdown j hj) (e j)
        (by rw [(he j hj).2]; exact Submodule.subset_span rfl)
      exact addValuation_le_of_eq_mul (hμO c hc) hce

  have hlam0 : lam ≠ 0 := div_ne_zero (heP0 _) (heP0 _)
  have hlamρ : lam = (ρ ls)⁻¹ := by rw [hlam, hρ, inv_div]
  have hP1 : (∏ j ∈ Finset.range (k₀ + 1), β j) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ (hee0 j))
  have hP2 : (∏ j ∈ Finset.range (k₀ + 1), algebraMap K L (e j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun j hj => (map_ne_zero _).2 (he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1)
  have hγ' : γ = (∏ j ∈ Finset.range (k₀ + 1), β j) / lam ^ ch.m := by
    rw [hγ, hγprod ls hls', hlamρ, inv_pow, div_inv_eq_mul, mul_comm]
  set U : L := algebraMap K L (G / ch.G) * (algebraMap K L n / γ) *
    ∏ j ∈ Finset.range (k₀ + 1), (β j / algebraMap K L (e j)) with hU
  have hGL : algebraMap K L ch.G ≠ 0 := (map_ne_zero _).2 hGch
  have htU : algebraMap K L (G * n / ∏ j ∈ Finset.range (k₀ + 1), e j) = U * (ch.g / lam) ^ ch.m := by
    rw [hU, div_pow, ch.g_pow, Finset.prod_div_distrib, hγ', map_div₀, map_mul, map_prod, map_div₀]
    field_simp
  have hμU : μ U = 0 := by
    rw [hU, AddValuation.map_mul, AddValuation.map_mul, hμG, addValuation_div_eq_zero μ hγ0 hμn,
      addValuation_prod_eq_zero μ _ _ (fun j hj => addValuation_div_eq_zero μ ((map_ne_zero _).2
        (he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1) (hμe j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).symm),
      zero_add, zero_add]
  have hgl0 : ch.g / lam ≠ 0 := div_ne_zero hg0 hlam0
  obtain ⟨b1, hb1⟩ := exists_int_val_eq_of_ne_zero μ hgl0
  have hμt : μ (algebraMap K L (G * n / ∏ j ∈ Finset.range (k₀ + 1), e j)) = ((ch.m * b1 : ℤ) : WithTop ℤ) := by
    rw [htU, AddValuation.map_mul, hμU, zero_add, AddValuation.map_pow, hb1, nsmul_intCast_eq_mul]

  have hfL : algebraMap K L f ≠ 0 := (map_ne_zero _).2 hf
  have h3 := hL3 (algebraMap K L f) hfL
  have hθf : (lam • ch.δ) (algebraMap K L f) = (ch.g / lam)⁻¹ * algebraMap K L (ch.l * D f) := by
    rw [Derivation.smul_apply, smul_eq_mul, ch.δ_eq, inv_div]; field_simp
  obtain ⟨νf, hνf⟩ := exists_int_val_eq_of_ne_zero ν hf
  obtain ⟨νD, hνD⟩ := exists_int_val_eq_of_ne_zero ν hD0
  have ht0 : G * n / ∏ j ∈ Finset.range (k₀ + 1), e j ≠ 0 := by
    refine div_ne_zero (mul_ne_zero hGe.1 hn0) (Finset.prod_ne_zero_iff.2 (fun j hj => ?_))
    exact (he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1
  obtain ⟨νt, hνt⟩ := exists_int_val_eq_of_ne_zero ν ht0
  rw [hθf, AddValuation.map_mul, val_inv_eq_neg_intCast μ hb1, hμν, hμν, hνf, hνD, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul,
    ← WithTop.coe_add, WithTop.coe_le_coe] at h3
  rw [hμν, hνt, nsmul_intCast_eq_mul, WithTop.coe_inj] at hμt
  rw [hνf, hνt, hνD, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe]
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hm' : (0 : ℤ) ≤ ch.m := by positivity
  have key : (N : ℤ) * (ch.m * νf + νt) ≤ N * (ch.m * νD) := by
    have := mul_le_mul_of_nonneg_left h3 hm'
    nlinarith
  exact le_of_mul_le_mul_left key hN'

end
end Foliation.Curves.GlobalStep
