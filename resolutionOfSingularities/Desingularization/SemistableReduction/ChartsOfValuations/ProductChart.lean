import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartAdaptedMonomial
import Desingularization.SemistableReduction.ChartsOfValuations.ToricAdjoinChart
import Desingularization.SemistableReduction.ChartsOfValuations.HenselizationInvarianceNearRoot
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.ProductChart Desingularization.SemistableReduction.Charts.TranscendentalAdjunction

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsProductChartSeeingMonomials_of_gaussExtension [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hA : AbhyankarInequality k Ω w) (hR : GaussExtensionRatRankResTrdeg k Ω w) (hP : PerronMultiplicative Ω w) (hS : ChartExtendsSameResidueField k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) : ExistsProductChartSeeingMonomials k Ω w := by
  classical
  intro K C a hG S
  have ha : a ≠ 0 := hG.1
  have hK := C.essFiniteType
  obtain ⟨htr, hc1, hc2⟩ := hR K a hK hG
  have hK' : Algebra.EssFiniteType k (K ⊔ k⟮a⟯ : IntermediateField k Ω) :=
    HenselizationInvariance.essFiniteType_sup_adjoin hK a
  set u := optionFrame C a with hu
  have hu0 := optionFrame_ne_zero C ha
  set S' : Finset (Option (Fin C.r) → ℤ) :=
    S.filter (fun n => w (laurentMonomial u n) < 1) ∪ Finset.univ.image (fun i : Fin C.r => Pi.single (some i) 1) with hS'
  have hS'lt : ∀ n ∈ S', w (laurentMonomial u n) < 1 := by
    intro n hn
    rcases Finset.mem_union.1 hn with hn | hn
    · exact (Finset.mem_filter.1 hn).2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn
      rw [laurentMonomial_single]
      exact (C.x_mem _).2
  have hSS' : ∀ n ∈ S, w (laurentMonomial u n) < 1 → n ∈ S' := fun n hn h1 =>
    Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hn, h1⟩)
  have hsing : ∀ i : Fin C.r, (Pi.single (some i) 1 : Option (Fin C.r) → ℤ) ∈ S' := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨r', cP, b, hrc, hVI, hlt, heq1, hpos, hzero, hmon⟩ := hP (Option (Fin C.r)) u hu0 S' hS'lt
  have huK : ∀ o, u o ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun o => by
    cases o
    · exact (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
    · exact (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_field_of_mem_localRing (C.x_mem _).1)
  have hr2 : C.r ≤ r' := by
    let E : (Fin C.r → ℤ) →ₗ[ℤ] (Option (Fin C.r) → ℤ) :=
      { toFun := fun a o => Option.elim o 0 a
        map_add' := fun a a' => by funext o; cases o <;> simp
        map_smul' := fun m a => by funext o; cases o <;> simp }
    let f : (Fin C.r → ℤ) →ₗ[ℤ] (Fin r' → ℤ) := LinearMap.pi fun j => (b.coord (.inl j)).comp E
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hj : ∀ j, b.repr (E a) (.inl j) = 0 := fun j => by
        have := congrFun ha j
        simpa [f] using this
      have hw1 : w (laurentMonomial u (E a)) = 1 := by
        rw [hmon (E a)]
        simp only [laurentMonomial, map_prod, map_zpow₀]
        refine Finset.prod_eq_one fun i _ => ?_
        rcases i with j | j
        · rw [hj j, zpow_zero]
        · rw [show (∏ x, w (u x) ^ (b (.inr j)) x) = w (laurentMonomial u (b (.inr j))) by simp [laurentMonomial, map_prod, map_zpow₀],
            heq1 j, one_zpow]
      have hprod : laurentMonomial u (E a) = laurentMonomial C.x a := by
        simp [laurentMonomial, Fintype.prod_option, E, u, optionFrame]
      rw [hprod] at hw1
      refine C.valIndep.2 a ?_
      simpa [laurentMonomial, map_prod, map_zpow₀] using hw1
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  have hcard : r' + cP = C.r + 1 := by simpa using hrc
  have hx'K : ∀ j, laurentMonomial u (b (.inl j)) ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun j => laurentMonomial_mem_intermediateField _ huK _
  have hx'0 : ∀ j, laurentMonomial u (b (.inl j)) ≠ 0 := fun j => laurentMonomial_ne_zero hu0 _
  have htrdeg := trdeg_sup_adjoin_of_transcendental htr
  rcases (by omega : cP = 0 ∨ cP = 1) with hc | hc
  · subst hc
    have hr' : r' = C.r + 1 := by omega
    have hcond : ∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h := by
      by_contra hne
      push Not at hne
      obtain ⟨n, hn, h, hh, e⟩ := hne
      have := (hc2 ⟨n, hn, h, hh, e⟩).1
      have h2 := le_ratRank_of_valIndep hw hA hK' hx'K hVI
      rw [this, ← C.r_eq] at h2
      omega
    obtain ⟨hrk, hres⟩ := hc1 hcond
    set x' : Fin r' → Ω := fun j => laurentMonomial u (b (.inl j)) with hx'
    have hdec : ∀ α, laurentMonomial u α = laurentMonomial x' (fun j => b.repr α (.inl j)) := by
      intro α
      rw [hmon α]
      simp only [laurentMonomial, Fintype.prod_sum_type, Fin.prod_univ_zero, mul_one]
      rfl
    set s : Finset Ω := Finset.univ.image x' with hs
    have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
    have hK'eq : (K ⊔ k⟮a⟯ : IntermediateField k Ω) = K ⊔ IntermediateField.adjoin k (s : Set Ω) := by
      apply le_antisymm
      · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
        have : a = laurentMonomial x' (fun j => b.repr (Pi.single none 1) (.inl j)) := by
          rw [← hdec, laurentMonomial_single]; rfl
        rw [this]
        exact laurentMonomial_mem_intermediateField _ (fun j => (le_sup_right : IntermediateField.adjoin k _ ≤ _)
          (IntermediateField.subset_adjoin k _ (by rw [hs_coe]; exact ⟨j, rfl⟩))) _
      · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
        intro z hz
        rw [hs_coe] at hz
        obtain ⟨j, rfl⟩ := hz
        exact hx'K j
    set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (s : Set Ω)) with hR'
    have hCR : C.R ≤ R' := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
    have hx'R : ∀ j, x' j ∈ R' := fun j =>
      le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (by rw [hs_coe]; exact ⟨j, rfl⟩)))
    obtain ⟨C', hC'R, hC'xy, hC'W⟩ := hS K (K ⊔ k⟮a⟯) C s r' C.c x' C.y R' hK'eq rfl
      (fun z hz => by rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hlt j).le)
      (fun i => ⟨hx'R i, hlt i⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
      (fun z hz => ⟨0, zero_mem _, by
        rw [sub_zero]; rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        exact MemIdealSpan.self (z := Sum.elim x' C.y) (Sum.inl j)⟩)
      (fun i => by
        rcases i with i | j
        · have := memIdealSpan_laurentMonomial_mul C.y hx'R hx'0 (one_mem R') _ (hpos _ (hsing i)) ⟨0, by omega⟩
          rw [mul_one, ← hdec, laurentMonomial_single] at this
          exact this
        · exact MemIdealSpan.self (z := Sum.elim x' C.y) (Sum.inr j))
      hVI (by rw [hrk, ← C.r_eq, hr']) (by rw [hres]; exact C.s_eq)
      (by rw [htrdeg, ← C.dim_eq, hr']; push_cast; ring)
    have hT' : ∀ z ∈ (s : Set Ω), ∃ α, z = laurentMonomial u α := by
      intro z hz; rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact ⟨_, rfl⟩
    obtain ⟨hmono, hsees, hCR', hden⟩ := isMonomial_isAdaptedMonomial_of_monomialBasis C C' ha b hmon (fun l => l.elim0) hzero (s : Set Ω) hC'R hT'
      (fun l => l.elim0) hC'xy
    obtain ⟨hr, hc, hxC', hyC'⟩ := hC'xy
    obtain ⟨hs', hWC'⟩ := hC'W
    let ψ : Option (Fin C.r) ≃ Fin r' ⊕ Fin 0 := Fintype.equivOfCardEq (by simp [hr'])
    let E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex :=
      Equiv.sumCongr (ψ.trans ((Equiv.sumEmpty (Fin r') (Fin 0)).trans (finCongr hr.symm)))
        (Equiv.sumCongr (finCongr hc.symm) (finCongr hs'.symm))
    obtain ⟨e, he⟩ := exists_equiv_valuation_det_jacobian_eq_one_of_basis C C' ha ψ b hmon E
      (by
        rintro (j | l)
        · simp [E, MonomialChart.coordinates, hxC', x']; rfl
        · exact l.elim0)
      (by
        rintro (j | l)
        · simp only [E, MonomialChart.logNormalizer, Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.apply_symm_apply,
            Equiv.sumEmpty_apply_inl, finCongr_apply, Sum.elim_inl, hxC', Fin.cast_cast, Fin.cast_eq_self]
          rw [← hu, div_self (hx'0 j), map_one]
        · exact l.elim0)
      (by rintro (j | l) <;> simp [E, MonomialChart.coordinates, hyC', hWC'])
      (by rintro (j | l) <;> rfl)
    refine ⟨C', ⟨hCR', ?_, fun i => ?_, hden, e, he⟩, fun n hn => hsees n fun h1 j => hpos n (hSS' n hn h1) j⟩
    · have := hmono (Pi.single none 1); rwa [laurentMonomial_single] at this
    · have := hmono (Pi.single (some i) 1); rwa [laurentMonomial_single] at this
  · subst hc
    have hr' : r' = C.r := by omega
    subst hr'
    set x' : Fin C.r → Ω := fun j => laurentMonomial u (b (.inl j)) with hx'
    set ζ : Ω := laurentMonomial u (b (.inr 0)) with hζ
    have hζ1 : w ζ = 1 := heq1 0
    have hdec : ∀ α, laurentMonomial u α = laurentMonomial x' (fun j => b.repr α (.inl j)) * ζ ^ b.repr α (.inr 0) := by
      intro α
      rw [hmon α, show laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr α) = ∏ i, laurentMonomial u (b i) ^ b.repr α i from rfl,
        Fintype.prod_sum_type, Fin.prod_univ_one]
      rfl
    set v := b (.inr 0) with hv
    set h : Ω := laurentMonomial C.x (fun i => v (some i)) with hh
    have hhK : h ∈ K := prod_mem fun i _ => zpow_mem (C.mem_field_of_mem_localRing (C.x_mem i).1) _
    have hζeq : ζ = a ^ v none * h := by
      simp [hζ, laurentMonomial, Fintype.prod_option, u, optionFrame, h, v]
    have he0 : v none ≠ 0 := by
      intro h0
      have h1 : w h = 1 := by rw [← hζ1, hζeq, h0, zpow_zero, one_mul]
      have hv0 : (fun i => v (some i)) = 0 :=
        C.valIndep.2 _ (by simpa [h, laurentMonomial, map_prod, map_zpow₀] using h1)
      apply b.ne_zero (.inr 0)
      funext o
      cases o
      · exact h0
      · exact congrFun hv0 _
    have hgauss : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ K) → ∀ i, w (H.coeff i) ≤ w (H.eval ζ) := by
      intro H hH i
      rcases lt_or_gt_of_ne he0 with hneg | hpos'
      · have hm : (((-(v none)).toNat : ℕ) : ℤ) = -(v none) := Int.toNat_of_nonneg (by omega)
        have e1 : ζ = h / a ^ (-(v none)).toNat := by
          rw [hζeq, div_eq_mul_inv, ← zpow_natCast, hm, zpow_neg, inv_inv, mul_comm]
        have h1 := hζ1
        rw [e1] at h1 ⊢
        exact valuation_coeff_le_eval_div_pow_of_isGaussVariable hG (by omega) hhK h1 H hH i
      · have hm : (((v none).toNat : ℕ) : ℤ) = v none := Int.toNat_of_nonneg hpos'.le
        have e1 : ζ = a ^ (v none).toNat * h := by
          rw [hζeq, ← zpow_natCast, hm]
        have h1 := hζ1
        rw [e1] at h1 ⊢
        exact valuation_coeff_le_eval_pow_mul_of_isGaussVariable hG (by omega) hhK h1 H hH i
    have hSnocResIndep : Desingularization.AlgebraicIndependentResidues k w (Fin.snoc (α := fun _ => Ω) C.W ζ) :=
      algebraicIndependent_residues_snoc_of_isGaussVariable hw C.resIndep (fun l => C.mem_field_of_mem_localRing (C.W_mem l)) (fun l => C.valuation_le_one (C.W_mem l)) hζ1 hgauss
    have hζK : ζ ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := laurentMonomial_mem_intermediateField _ huK _
    have hcond : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h := by
      by_contra hne
      push Not at hne
      have := (hc1 hne).2
      have h2 := le_resTrdeg_of_resIndep hw hA hK' (W := Fin.snoc (α := fun _ => Ω) C.W ζ) (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hζK
        · simpa using (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_field_of_mem_localRing (C.W_mem j))) hSnocResIndep
      rw [this, ← C.s_eq] at h2
      omega
    obtain ⟨hrk, hres⟩ := hc2 hcond
    set s : Finset Ω := Finset.univ.image x' with hs
    have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
    have hgenF : ∀ F : IntermediateField k Ω, ζ ∈ F → (∀ j, x' j ∈ F) → ∀ α, laurentMonomial u α ∈ F := by
      intro F h1 h2 α
      rw [hdec α]
      exact mul_mem (laurentMonomial_mem_intermediateField F h2 _) (zpow_mem h1 _)
    have hK'eq : (K ⊔ k⟮a⟯ : IntermediateField k Ω) =
        K ⊔ IntermediateField.adjoin k (insert ζ (s : Set Ω)) := by
      apply le_antisymm
      · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
        have := hgenF (K ⊔ IntermediateField.adjoin k (insert ζ (s : Set Ω)))
          ((le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)))
          (fun j => (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _
            (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact ⟨j, rfl⟩)))) (Pi.single none 1)
        rwa [laurentMonomial_single] at this
      · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
        rintro z (rfl | hz)
        · exact hζK
        · rw [hs_coe] at hz
          obtain ⟨j, rfl⟩ := hz
          exact hx'K j
    set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (insert ζ (s : Set Ω))) with hR'
    have hCR : C.R ≤ R' := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
    have hadjR : ∀ z ∈ insert ζ (s : Set Ω), z ∈ R' := fun z hz =>
      le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin hz))
    have hζR : ζ ∈ R' := hadjR _ (Set.mem_insert _ _)
    have hx'R : ∀ j, x' j ∈ R' := fun j => hadjR _ (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact ⟨j, rfl⟩))
    have hζpow : ∀ n : ℤ, ζ ^ n ∈ R' := Desingularization.SemistableReduction.Charts.TranscendentalAdjunction.zpow_mem_of_inv_mem hζR (inv_mem_localizationAtCenterSubalgebra hζR hζ1)
    obtain ⟨C', hC'R, hC'xy, hC'W⟩ := hT K (K ⊔ k⟮a⟯) C s ζ C.r C.c x' C.y R' hK'eq rfl
      (fun z hz => by rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hlt j).le)
      (fun i => ⟨hx'R i, hlt i⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
      (fun z hz => by
        rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        exact MemIdealSpan.self (z := Sum.elim x' C.y) (Sum.inl j))
      (fun i => by
        rcases i with i | j
        · have := memIdealSpan_laurentMonomial_mul C.y hx'R hx'0 (hζpow (b.repr (Pi.single (some i) 1) (.inr 0))) _
            (hpos _ (hsing i)) i
          rw [← hdec, laurentMonomial_single] at this
          exact this
        · exact MemIdealSpan.self (z := Sum.elim x' C.y) (Sum.inr j))
      hSnocResIndep hVI (by rw [hrk, ← C.r_eq]) (by rw [hres, C.s_eq])
      (by rw [htrdeg, ← C.dim_eq]; push_cast; ring)
    have hT' : ∀ z ∈ insert ζ (s : Set Ω), ∃ α, z = laurentMonomial u α := by
      rintro z (rfl | hz)
      · exact ⟨_, rfl⟩
      · rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact ⟨_, rfl⟩
    obtain ⟨hmono, hsees, hCR', hden⟩ := isMonomial_isAdaptedMonomial_of_monomialBasis C C' ha b hmon heq1 hzero (insert ζ (s : Set Ω)) hC'R hT'
      (fun l => by obtain rfl : l = 0 := Subsingleton.elim _ _; rw [hC'R]; exact hζR) hC'xy
    obtain ⟨hr, hc, hxC', hyC'⟩ := hC'xy
    obtain ⟨hs', hWC'⟩ := hC'W
    let ψ : Option (Fin C.r) ≃ Fin C.r ⊕ Fin 1 := Fintype.equivOfCardEq (by simp)
    let F : (Fin C.r ⊕ Fin 1) ⊕ (Fin C.c ⊕ Fin C.s) ≃ Fin C.r ⊕ (Fin C.c ⊕ Fin (C.s + 1)) :=
      (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
        (((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _)).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))
    let E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex :=
      ((Equiv.sumCongr ψ (Equiv.refl _)).trans F).trans
        (Equiv.sumCongr (finCongr hr.symm) (Equiv.sumCongr (finCongr hc.symm) (finCongr hs'.symm)))
    have hl : Fin.natAdd C.s (0 : Fin 1) = Fin.last C.s := Fin.ext (by simp)
    have hcl : ∀ l : Fin C.s, (Fin.castAdd 1 l : Fin (C.s + 1)) = Fin.castSucc l := fun l => rfl
    obtain ⟨e, he⟩ := exists_equiv_valuation_det_jacobian_eq_one_of_basis C C' ha ψ b hmon E
      (by
        rintro (j | l)
        · simp [E, F, MonomialChart.coordinates, hxC', x']; rfl
        · obtain rfl : l = 0 := Subsingleton.elim _ _
          simp [E, F, MonomialChart.coordinates, hWC', hl]; rfl)
      (by
        rintro (j | l)
        · simp only [E, F, MonomialChart.logNormalizer, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply,
            Equiv.sumAssoc_apply_inl_inl, Equiv.refl_apply, finCongr_apply, Sum.elim_inl, hxC', Fin.cast_cast,
            Fin.cast_eq_self]
          rw [← hu, div_self (hx'0 j), map_one]
        · obtain rfl : l = 0 := Subsingleton.elim _ _
          simp [E, F, MonomialChart.logNormalizer]
          rw [← hu]; exact hζ1)
      (by rintro (j | l) <;> simp [E, F, MonomialChart.coordinates, hyC', hWC', hcl])
      (by rintro (j | l) <;> rfl)
    refine ⟨C', ⟨hCR', ?_, fun i => ?_, hden, e, he⟩, fun n hn => hsees n fun h1 j => hpos n (hSS' n hn h1) j⟩
    · have := hmono (Pi.single none 1); rwa [laurentMonomial_single] at this
    · have := hmono (Pi.single (some i) 1); rwa [laurentMonomial_single] at this

end Desingularization.SemistableReduction.Charts
