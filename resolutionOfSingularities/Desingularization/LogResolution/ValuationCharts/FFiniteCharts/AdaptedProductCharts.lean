import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartAdjoinGaussUnits
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem exists_isProductChart_isAdaptedMonomial (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω)
    (hG : IsGaussVariable w K a) (S : Finset (Option (Fin C.r) → ℤ)) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), C'.c = C.c ∧ IsProductChart C a C' ∧ (∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ) ∧
      ∀ n ∈ S, C'.IsAdaptedMonomial (laurentMonomial (fun o => Option.elim o a C.x) n) := by
  classical
  have ha : a ≠ 0 := hG.1
  have hSp := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C
  have hKle : K ≤ K ⊔ k⟮a⟯ := le_sup_left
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
  obtain ⟨r', cP, b, hrc, hVI, hlt, heq1, hpos, hzero, hmon⟩ := exists_basis_multiplicativelyIndependentValues_laurentMonomial (Option (Fin C.r)) u hu0 S' hS'lt
  have huK : ∀ o, u o ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun o => by
    cases o
    · exact (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
    · exact (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_of_mem_centerRing (C.x_mem _).1)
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
  have hx'K : ∀ j, laurentMonomial u (b (.inl j)) ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun j => laurentMonomial_mem _ huK _
  have hx'0 : ∀ j, laurentMonomial u (b (.inl j)) ≠ 0 := fun j => laurentMonomial_ne_zero hu0 _
  obtain ⟨hrk, hResidueIntegral, hPB⟩ := rationalRank_eq_and_residueIntegral_of_optionFrame_basis C hG hSp b u hu hVI heq1 hzero hmon hx'K
  rcases (by omega : cP = 0 ∨ cP = 1) with hc | hc
  · subst hc
    have hr' : r' = C.r + 1 := by omega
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
        exact laurentMonomial_mem _ (fun j => (le_sup_right : IntermediateField.adjoin k _ ≤ _)
          (IntermediateField.subset_adjoin k _ (by rw [hs_coe]; exact ⟨j, rfl⟩))) _
      · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
        intro z hz
        rw [hs_coe] at hz
        obtain ⟨j, rfl⟩ := hz
        exact hx'K j
    set R' := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (s : Set Ω)) with hR'
    have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
    have hx'R : ∀ j, x' j ∈ R' := fun j =>
      le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (by rw [hs_coe]; exact ⟨j, rfl⟩)))
    have hR1 : ∀ f ∈ R', w f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) (by
      intro z hz; rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact (hlt j).le))
    have hE : Set.range (Fin.elim0 : Fin 0 → Ω) ∪ (s : Set Ω) = s := by simp
    have hA0 : Fin.append C.W (Fin.elim0 : Fin 0 → Ω) = C.W := by
      funext l; exact Fin.append_left C.W _ l
    obtain ⟨C', hC'R, hC'xy, hC'W, hC'G⟩ := exists_chart_extension_of_isGaussTuple hw C (Fin.elim0 : Fin 0 → Ω) (isGaussTuple_fin_zero K) (fun i => i.elim0) s x' C.y R'
      (by rw [hE]; exact hK'eq) (by rw [hE])
      (fun z hz => by rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hlt j).le)
      (fun i => ⟨hx'R i, hlt i⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
      (fun z hz => by
        rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        exact MemIdealSpan.apply (z := Sum.elim x' C.y) (Sum.inl j))
      (fun i => by
        rcases i with i | j
        · have := memIdealSpan_laurentMonomial_mul C.y hx'R hx'0 (one_mem R') _ (hpos _ (hsing i)) ⟨0, by omega⟩
          rw [mul_one, ← hdec, laurentMonomial_single] at this
          exact this
        · exact MemIdealSpan.apply (z := Sum.elim x' C.y) (Sum.inr j))
      hVI hrk (hResidueIntegral R' hCR hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) fun l => l.elim0)
      (by
        rw [hA0]
        refine hPB _ ?_ (by simp [hr']; ring) fun F hF => ⟨?_, fun j => hF (.inr (.inl j)), fun l => hF (.inr (.inr l))⟩
        · rintro (i | j | l)
          exacts [hx'K i, hKle (C.mem_of_mem_centerRing (C.y_mem j).1), hKle (C.mem_of_mem_centerRing (C.W_mem l))]
        · rintro (j | l)
          exacts [hF (.inl j), l.elim0])
    rw [hA0] at hC'W
    have hT' : ∀ z ∈ (s : Set Ω), ∃ α, z = laurentMonomial u α := by
      intro z hz; rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact ⟨_, rfl⟩
    obtain ⟨hmono, hsees, hCR', hden⟩ := isMonomial_and_isAdaptedMonomial_of_basis C C' ha b hmon (fun l => l.elim0) hzero (s : Set Ω) hC'R hT'
      (fun l => l.elim0) hC'xy
    obtain ⟨hr, hc, hxC', hyC'⟩ := hC'xy
    obtain ⟨hs', hWC'⟩ := hC'W
    let ψ : Option (Fin C.r) ≃ Fin r' ⊕ Fin 0 := Fintype.equivOfCardEq (by simp [hr'])
    let E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex :=
      Equiv.sumCongr (ψ.trans ((Equiv.sumEmpty (Fin r') (Fin 0)).trans (finCongr hr.symm)))
        (Equiv.sumCongr (finCongr hc.symm) (finCongr hs'.symm))
    obtain ⟨e, he⟩ := exists_equiv_valuation_jacobian_det_eq_one C C' ha ψ b hmon E
      (by
        rintro (j | l)
        · simp [E, ValuationChart.coords, hxC', x']; rfl
        · exact l.elim0)
      (by
        rintro (j | l)
        · simp only [E, ValuationChart.logNormalizer, Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.apply_symm_apply,
            Equiv.sumEmpty_apply_inl, finCongr_apply, Sum.elim_inl, hxC', Fin.cast_cast, Fin.cast_eq_self]
          rw [← hu, div_self (hx'0 j), map_one]
        · exact l.elim0)
      (by rintro (j | l) <;> simp [E, ValuationChart.coords, hyC', hWC'])
      (by rintro (j | l) <;> rfl)
    refine ⟨C', hc, ⟨hCR', ?_, fun i => ?_, hden, e, he⟩, hC'G, fun n hn => hsees n fun h1 j => hpos n (hSS' n hn h1) j⟩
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
    have hhK : h ∈ K := prod_mem fun i _ => zpow_mem (C.mem_of_mem_centerRing (C.x_mem i).1) _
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
    have hζG : IsGaussTuple w K (fun _ : Fin 1 => ζ) := isGaussTuple_fin_one_of_isGaussVariable ⟨fun h0 => by rw [h0] at hζ1; simp at hζ1, fun H hH i => by
      rw [hζ1, one_pow, mul_one]; exact hgauss H hH i⟩
    have hζK : ζ ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := laurentMonomial_mem _ huK _
    set s : Finset Ω := Finset.univ.image x' with hs
    have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
    have hgenF : ∀ F : IntermediateField k Ω, ζ ∈ F → (∀ j, x' j ∈ F) → ∀ α, laurentMonomial u α ∈ F := by
      intro F h1 h2 α
      rw [hdec α]
      exact mul_mem (laurentMonomial_mem F h2 _) (zpow_mem h1 _)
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
    set R' := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (insert ζ (s : Set Ω))) with hR'
    have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
    have hadjR : ∀ z ∈ insert ζ (s : Set Ω), z ∈ R' := fun z hz =>
      le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin hz))
    have hζR : ζ ∈ R' := hadjR _ (Set.mem_insert _ _)
    have hx'R : ∀ j, x' j ∈ R' := fun j => hadjR _ (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact ⟨j, rfl⟩))
    have hζpow : ∀ n : ℤ, ζ ^ n ∈ R' := zpow_mem_of_inv_mem hζR (inv_mem_centerSubalgebra hζR hζ1)
    have hR1 : ∀ f ∈ R', w f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) (by
      rintro z (rfl | hz)
      · exact hζ1.le
      · rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact (hlt j).le))
    have hE : Set.range (fun _ : Fin 1 => ζ) ∪ (s : Set Ω) = insert ζ (s : Set Ω) := by simp
    have hA1 : Fin.append C.W (fun _ : Fin 1 => ζ) = Fin.snoc (α := fun _ => Ω) C.W ζ := Fin.append_right_eq_snoc _ _
    obtain ⟨C', hC'R, hC'xy, hC'W, hC'G⟩ := exists_chart_extension_of_isGaussTuple hw C (fun _ : Fin 1 => ζ) hζG (fun _ => hζ1) s x' C.y R'
      (by rw [hE]; exact hK'eq) (by rw [hE])
      (fun z hz => by rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hlt j).le)
      (fun i => ⟨hx'R i, hlt i⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
      (fun z hz => by
        rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        exact MemIdealSpan.apply (z := Sum.elim x' C.y) (Sum.inl j))
      (fun i => by
        rcases i with i | j
        · have := memIdealSpan_laurentMonomial_mul C.y hx'R hx'0 (hζpow (b.repr (Pi.single (some i) 1) (.inr 0))) _
            (hpos _ (hsing i)) i
          rw [← hdec, laurentMonomial_single] at this
          exact this
        · exact MemIdealSpan.apply (z := Sum.elim x' C.y) (Sum.inr j))
      hVI hrk (hResidueIntegral R' hCR hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) fun l => by
        obtain rfl : l = 0 := Subsingleton.elim _ _; exact hζR)
      (by
        refine hPB _ ?_ (by simp; ring) fun F hF => ⟨?_, fun j => hF (.inr (.inl j)), fun l => ?_⟩
        · rintro (i | j | l)
          · exact hx'K i
          · exact hKle (C.mem_of_mem_centerRing (C.y_mem j).1)
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
            · simpa using hKle (C.mem_of_mem_centerRing (C.W_mem i))
            · simpa using hζK
        · rintro (j | l)
          · exact hF (.inl j)
          · obtain rfl : l = 0 := Subsingleton.elim _ _
            simpa using hF (.inr (.inr (Fin.natAdd C.s 0)))
        · simpa using hF (.inr (.inr (Fin.castAdd 1 l))))
    rw [hA1] at hC'W
    have hT' : ∀ z ∈ insert ζ (s : Set Ω), ∃ α, z = laurentMonomial u α := by
      rintro z (rfl | hz)
      · exact ⟨_, rfl⟩
      · rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact ⟨_, rfl⟩
    obtain ⟨hmono, hsees, hCR', hden⟩ := isMonomial_and_isAdaptedMonomial_of_basis C C' ha b hmon heq1 hzero (insert ζ (s : Set Ω)) hC'R hT'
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
    obtain ⟨e, he⟩ := exists_equiv_valuation_jacobian_det_eq_one C C' ha ψ b hmon E
      (by
        rintro (j | l)
        · simp [E, F, ValuationChart.coords, hxC', x']; rfl
        · obtain rfl : l = 0 := Subsingleton.elim _ _
          simp [E, F, ValuationChart.coords, hWC', hl]; rfl)
      (by
        rintro (j | l)
        · simp only [E, F, ValuationChart.logNormalizer, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply,
            Equiv.sumAssoc_apply_inl_inl, Equiv.refl_apply, finCongr_apply, Sum.elim_inl, hxC', Fin.cast_cast,
            Fin.cast_eq_self]
          rw [← hu, div_self (hx'0 j), map_one]
        · obtain rfl : l = 0 := Subsingleton.elim _ _
          simp [E, F, ValuationChart.logNormalizer]
          rw [← hu]; exact hζ1)
      (by rintro (j | l) <;> simp [E, F, ValuationChart.coords, hyC', hWC', hcl])
      (by rintro (j | l) <;> rfl)
    refine ⟨C', hc, ⟨hCR', ?_, fun i => ?_, hden, e, he⟩, hC'G, fun n hn => hsees n fun h1 j => hpos n (hSS' n hn h1) j⟩
    · have := hmono (Pi.single none 1); rwa [laurentMonomial_single] at this
    · have := hmono (Pi.single (some i) 1); rwa [laurentMonomial_single] at this

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
