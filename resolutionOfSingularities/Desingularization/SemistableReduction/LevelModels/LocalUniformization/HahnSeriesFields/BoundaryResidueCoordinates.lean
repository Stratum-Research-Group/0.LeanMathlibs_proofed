import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartRankSucc
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartDecomposition
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BoundaryResidueCoord
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ValueMapKernels

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def adjoinBoundaryResidueCoord {K : IntermediateField k Ω} (C : ValuationChart w K) : IntermediateField k Ω :=
  adjoin k (Set.range C.x ∪ Set.range C.W)

theorem boundaryCoord_mem_adjoinBoundaryResidueCoord {K : IntermediateField k Ω} (C : ValuationChart w K) (i : Fin C.r) : C.x i ∈ adjoinBoundaryResidueCoord C :=
  subset_adjoin k _ (Or.inl ⟨i, rfl⟩)

theorem residueCoord_mem_adjoinBoundaryResidueCoord {K : IntermediateField k Ω} (C : ValuationChart w K) (l : Fin C.s) : C.W l ∈ adjoinBoundaryResidueCoord C :=
  subset_adjoin k _ (Or.inr ⟨l, rfl⟩)

theorem mem_adjoinBoundaryResidueCoord_of_hasParameters {L : IntermediateField k Ω} {C' : ValuationChart w L} {r c : ℕ} {x' : Fin r → Ω} {y' : Fin c → Ω}
    (h : C'.HasParameters x' y') (j : Fin r) : x' j ∈ adjoinBoundaryResidueCoord C' := by
  obtain ⟨hr, -, hx, -⟩ := h
  have := hx (Fin.cast hr.symm j)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  rw [← this]; exact boundaryCoord_mem_adjoinBoundaryResidueCoord C' _

theorem mem_adjoinBoundaryResidueCoord_of_hasResidueCoordinates {L : IntermediateField k Ω} {C' : ValuationChart w L} {s : ℕ} {W' : Fin s → Ω}
    (h : C'.HasResidueCoordinates W') (l : Fin s) : W' l ∈ adjoinBoundaryResidueCoord C' := by
  obtain ⟨hs, hW⟩ := h
  have := hW (Fin.cast hs.symm l)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  rw [← this]; exact residueCoord_mem_adjoinBoundaryResidueCoord C' _

theorem exists_chart_sup_adjoin_of_isGaussVariable_of_pow_eq [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a)
    (hPowValuationInK : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), adjoinBoundaryResidueCoord C ≤ adjoinBoundaryResidueCoord C' ∧ a ∈ adjoinBoundaryResidueCoord C' := by
  classical
  have ha : a ≠ 0 := hG.1
  have hxF : ∀ i, C.x i ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun i =>
    (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_field_of_mem_ring (C.x_mem _).1)
  have haF : a ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) :=
    (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
  obtain ⟨e, ν, γ, π', ϖ, x0', x', ζ, he, hγ, hζ, hζ1, hπ', hπ'1, hprod, hx0', -, hϖ1, hx', hVI', hdec, hΛ⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_coordinates_eq_smul_mem_modelSubalgebra (ProductChartsFromDecompositions.isAlgClosedNontrivialCountableValued_of_chart C hw) hP C.valIndep ha (K ⊔ k⟮a⟯) hxF haF
      (ProductChartsFromDecompositions.le_numBoundaryCoord_of_valuesMulIndependent hw hA hR C hG hPowValuationInK) (ProductChartsFromDecompositions.prescribedMonomials C) (ProductChartsFromDecompositions.prescribedMonomials_ne_zero_and_lt_one C)
  obtain ⟨C', -, h2, h3, -⟩ := ProductChartsFromDecompositions.exists_valuationChart_sup_adjoin_of_decomposition hw hA hR hT C hG hPowValuationInK he hγ hζ hζ1 hπ' hπ'1 hprod hx0' hϖ1
    hx' hVI' hdec hΛ
  have hζF : ζ ∈ adjoinBoundaryResidueCoord C' := by
    have := mem_adjoinBoundaryResidueCoord_of_hasResidueCoordinates h3 (Fin.last C.s)
    rwa [Fin.snoc_last] at this
  have hmem : ∀ (γ' : k) (α : Fin C.r → ℤ) (β : ℤ), algebraMap k Ω γ' * laurentMonomial x' α * ζ ^ β ∈ adjoinBoundaryResidueCoord C' :=
    fun γ' α β => mul_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (prod_mem fun j _ => zpow_mem (mem_adjoinBoundaryResidueCoord_of_hasParameters h2 j) _)) (zpow_mem hζF _)
  refine ⟨C', adjoin_le_iff.2 ?_, ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨γ', α, β, -, h, -⟩ := hdec (Pi.single i 1) 0
      rw [laurentMonomial_single, zpow_zero, mul_one] at h
      exact h ▸ hmem γ' α β
    · have := mem_adjoinBoundaryResidueCoord_of_hasResidueCoordinates h3 (Fin.castSucc l)
      rwa [Fin.snoc_castSucc] at this
  · obtain ⟨γ', α, β, -, h, -⟩ := hdec 0 1
    have h0 : laurentMonomial C.x 0 = 1 := by simp [laurentMonomial]
    rw [h0, one_mul, zpow_one] at h
    exact h ▸ hmem γ' α β

theorem exists_chart_sup_adjoin_of_pow_ne_valuation [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w) (hS : ChartExtendsSameResidue k Ω w)
    (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a)
    (hPowNotInK : ∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), adjoinBoundaryResidueCoord C ≤ adjoinBoundaryResidueCoord C' ∧ a ∈ adjoinBoundaryResidueCoord C' := by
  classical
  have ha : a ≠ 0 := hG.1
  have hK := C.essFiniteType
  obtain ⟨htr, hc1, -⟩ := hR K a hK hG
  obtain ⟨hrk, hres⟩ := hc1 hPowNotInK
  have hG' : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) := by
    rcases hw with h | h
    · exact absurd (h _ C.pi_ne ▸ C.pi_lt) (lt_irrefl _)
    · exact h
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hmK : ∀ β : Fin C.r → ℤ, laurentMonomial C.x β ∈ K := fun β => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem K (fun i => C.mem_field_of_mem_ring (C.x_mem i).1) _
  have hk0 : ∀ v : Option (Fin C.r) → ℤ,
      (∃ γ : k, γ ≠ 0 ∧ w (laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) v) = w (algebraMap k Ω γ)) → v = 0 := by
    intro v hv
    refine LocalUniformization.LaurentMonomialValuation.eq_zero_of_valuation_laurentMonomial_eq_const C.valIndep v hv ?_
    obtain ⟨γ, hγ, h1⟩ := hv
    rw [LocalUniformization.LaurentMonomialValuation.laurentMonomial_optionVariables, map_mul, map_zpow₀] at h1
    have hm0 : w (laurentMonomial C.x (fun i => v (some i))) ≠ 0 := (Valuation.ne_zero_iff w).2 (laurentMonomial_ne_zero hx0 _)
    have ha0 : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
    have hz : w a ^ v none ≠ 0 := zpow_ne_zero _ ha0
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · apply hPowNotInK (-v none).toNat (by omega) (laurentMonomial C.x (fun i => v (some i)) / algebraMap k Ω γ)
        (div_mem (hmK _) (IntermediateField.algebraMap_mem K γ))
      rw [map_div₀, ← h1, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
      field_simp
    · apply hPowNotInK (v none).toNat (by omega) (algebraMap k Ω γ / laurentMonomial C.x (fun i => v (some i)))
        (div_mem (IntermediateField.algebraMap_mem K γ) (hmK _))
      rw [map_div₀, ← h1, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      field_simp
  set v0 : Option (Fin C.r) → ℤ := fun o => o.elim 0 (fun _ => -1) with hv0
  have hx0eq : C.x0 = algebraMap k Ω C.π * laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) v0 := by
    rw [LocalUniformization.LaurentMonomialValuation.laurentMonomial_optionVariables]
    have hp : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
    rw [← C.prod_eq]
    simp only [hv0, Option.elim, zpow_zero, mul_one, laurentMonomial, zpow_neg, zpow_one, Finset.prod_inv_distrib]
    field_simp
  set Λ : Finset (k × (Option (Fin C.r) → ℤ)) := insert (C.π, v0)
    (Finset.univ.image fun i : Fin C.r => ((1 : k), (Pi.single (some i) 1 : Option (Fin C.r) → ℤ))) with hΛdef
  have hΛ : ∀ m ∈ Λ, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) m.2) < 1 := by
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact ⟨C.pi_ne, by rw [← hx0eq]; exact C.x0_mem.2⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
      refine ⟨one_ne_zero, ?_⟩
      rw [map_one, one_mul, laurentMonomial_single]
      exact (C.x_mem i).2
  obtain ⟨r', π', ϖ, x0', x', hr', hπ', hπlt, hprod, hx0w, hϖ, hϖlt, hx', hVI, hdec, hΛ', b, sc, hsc, hfac⟩ :=
    LocalUniformization.LaurentMonomialValuation.exists_basis_valuesMulIndependent_of_rank_succ hG' hP hx0 ha hk0 Λ hΛ
  have huK : ∀ o, LocalUniformization.LaurentMonomialValuation.optionVariables a C.x o ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun o => by
    cases o
    · exact (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
    · exact (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_field_of_mem_ring (C.x_mem _).1)
  have hx'K : ∀ j, x' j ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := by
    intro j
    rw [(hsc j).2]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ huK _)
  have hp' : ∏ j, x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hx' j).1
  have hx0'eq : x0' = algebraMap k Ω π' * laurentMonomial x' (fun _ => -1) := by
    simp only [laurentMonomial, zpow_neg, zpow_one, Finset.prod_inv_distrib]
    rw [← hprod]; field_simp
  have hx0'K : x0' ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := by
    rw [hx0'eq]; exact mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ hx'K _)
  set s : Finset Ω := insert x0' (Finset.univ.image x') with hs
  set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (s : Set Ω)) with hR'
  have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have hsR : ∀ z ∈ s, z ∈ R' := fun z hz =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (groundValuationRing k w) _ ≤ _) (Algebra.subset_adjoin (Finset.mem_coe.2 hz)))
  have hx's : ∀ j, x' j ∈ s := fun j => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hx'R : ∀ j, x' j ∈ R' := fun j => hsR _ (hx's j)
  have hx0'R : x0' ∈ R' := hsR _ (Finset.mem_insert_self _ _)
  have hTpR : Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x' ≤ R' := Algebra.adjoin_le (by
    rintro z (rfl | ⟨j, rfl⟩)
    · exact hx0'R
    · exact hx'R j)
  have hK'eq : (K ⊔ k⟮a⟯ : IntermediateField k Ω) = K ⊔ IntermediateField.adjoin k (s : Set Ω) := by
    apply le_antisymm
    · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
      obtain ⟨γ', α, -, he⟩ := hdec (Pi.single none 1)
      rw [laurentMonomial_single] at he
      change a = _ at he
      rw [he]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ (fun j =>
        (le_sup_right : IntermediateField.adjoin k _ ≤ _)
          (IntermediateField.subset_adjoin k _ (Finset.mem_coe.2 (hx's j)))) _)
    · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
      intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with hz0 | hz
      · rw [hz0]; exact hx0'K
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact hx'K j
  have hInC : ∀ m ∈ Λ, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' C.y) (algebraMap k Ω m.1 * laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) m.2) := by
    intro m hm
    obtain ⟨g, hg, he⟩ := hΛ' m hm
    rw [he]; exact memIdealSpanSupMaximalIdealOfBase_algebraMap_mul _ hϖlt (hTpR hg)
  obtain ⟨C', hC'R, hC'xy, hC'W, -⟩ := hS K (K ⊔ k⟮a⟯) C s r' C.c π' x0' x' C.y R' hK'eq rfl
    (fun z hz => by
      rcases Finset.mem_insert.1 hz with hz0 | hz
      · rw [hz0]; exact hx0w.le
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hx' j).2.1.le)
    hπ' hπlt hprod ⟨hx0'R, hx0w⟩ (fun i => ⟨hx'R i, (hx' i).2.1⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
    (fun z hz => ⟨0, zero_mem _, by
      rw [sub_zero]
      rcases Finset.mem_insert.1 hz with hz0 | hz
      · rw [hz0]; exact memIdealSpanSupMaximalIdealOfBase_self (maxIdealGenerators x0' x' C.y) (Sum.inl ())
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact memIdealSpanSupMaximalIdealOfBase_self (maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inl j))⟩)
    (fun i => by
      rcases i with ⟨⟩ | i | j
      · show MemIdealSpanSupMaximalIdealOfBase R' _ C.x0
        rw [hx0eq]; exact hInC _ (Finset.mem_insert_self _ _)
      · show MemIdealSpanSupMaximalIdealOfBase R' _ (C.x i)
        have hh := hInC ((1 : k), (Pi.single (some i) 1 : Option (Fin C.r) → ℤ))
          (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
        rw [map_one, one_mul, laurentMonomial_single] at hh
        exact hh
      · show MemIdealSpanSupMaximalIdealOfBase R' _ (C.y j)
        exact memIdealSpanSupMaximalIdealOfBase_self (maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inr j)))
    hVI (by rw [hrk, ← C.r_eq, hr']) (by rw [hres]; exact C.s_eq)
    (by rw [trdeg_sup_adjoin_of_transcendental htr, ← C.dim_eq, hr']; push_cast; ring)
  have hmem : ∀ (γ' : k) (α : Fin r' → ℤ), algebraMap k Ω γ' * laurentMonomial x' α ∈ adjoinBoundaryResidueCoord C' :=
    fun γ' α => mul_mem (IntermediateField.algebraMap_mem _ _)
      (prod_mem fun j _ => zpow_mem (mem_adjoinBoundaryResidueCoord_of_hasParameters hC'xy j) _)
  refine ⟨C', adjoin_le_iff.2 ?_, ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨γ', α, -, h⟩ := hdec (Pi.single (some i) 1)
      rw [laurentMonomial_single] at h
      change C.x i = _ at h
      exact h ▸ hmem γ' α
    · exact mem_adjoinBoundaryResidueCoord_of_hasResidueCoordinates hC'W l
  · obtain ⟨γ', α, -, h⟩ := hdec (Pi.single none 1)
    rw [laurentMonomial_single] at h
    change a = _ at h
    exact h ▸ hmem γ' α

theorem exists_chart_sup_adjoin_of_isGaussVariable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w) (hS : ChartExtendsSameResidue k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), adjoinBoundaryResidueCoord C ≤ adjoinBoundaryResidueCoord C' ∧ a ∈ adjoinBoundaryResidueCoord C' := by
  by_cases hPowValuationInK : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h
  · exact exists_chart_sup_adjoin_of_isGaussVariable_of_pow_eq hw hA hR hP hT K C a hG hPowValuationInK
  · exact exists_chart_sup_adjoin_of_pow_ne_valuation hw hR hP hS K C a hG fun n hn h hh he => hPowValuationInK ⟨n, hn, h, hh, he⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BoundaryResidueCoord
