import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.MonomialChartExtension
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_monomialBasisChange {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) {jT : ℕ} (T : Fin jT → Ω)
    (hT0 : ∀ i, T i ≠ 0) (hT1 : ∀ i, normValuation Ω (T i) < 1) (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) :
    ∃ D : MonomialBasisChange C₀.x T, (∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j)) ∧
      (∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → ∀ j, 0 < D.b.repr γ (Sum.inl j)) ∧
      ∀ γ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) = 1 → ∀ j, D.b.repr γ (Sum.inl j) = 0 := by
  classical
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  obtain ⟨S, hS, hxS, hTS, hΦS⟩ : ∃ S : Finset (Fin C₀.r ⊕ Fin jT → ℤ),
      (∀ a ∈ S, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) a) < 1) ∧ (∀ i, Pi.single (Sum.inl i) 1 ∈ S) ∧
      (∀ m, Pi.single (Sum.inr m) 1 ∈ S) ∧
      ∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → γ ∈ S := by
    refine ⟨(Finset.univ.image fun i => Pi.single (Sum.inl i) 1) ∪
      (Finset.univ.image fun m => Pi.single (Sum.inr m) 1) ∪
      Φ.filter (fun γ => normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1), fun a ha => ?_, fun i => ?_, fun m => ?_,
      fun γ hγ h1 => ?_⟩
    · rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_union.1 ha with ha | ha
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
          rw [laurentMonomial_single]; exact (C₀.x_mem i).2
        · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ha
          rw [laurentMonomial_single]; exact hT1 m
      · exact (Finset.mem_filter.1 ha).2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hγ, h1⟩)
  obtain ⟨r', c', b, hrc, hVI, hlt, heq1, hpos, hz, hmon⟩ :=
    LocalUniformizationCharts.TrivialOnGroundField.existsMonomialBasis (Ω := Ω) (w := normValuation Ω) _ (Sum.elim C₀.x T) hu S hS
  exact ⟨⟨r', c', b, by simpa using hrc, hVI, hlt, heq1, fun i j => hpos _ (hxS i) j, hmon⟩,
    fun m j => hpos _ (hTS m) j, fun γ hγ h1 j => hpos _ (hΦS γ hγ h1) j, hz⟩

set_option maxHeartbeats 800000 in
theorem exists_isMonomialChartExtension [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) (A₂ : Subalgebra k Ω) (hA₂ : IsAffineModel κg (normValuation Ω) K A₂)
    (hC₀ : (C₀.R : Set Ω) = centerLocalization (normValuation Ω) A₂) {jT : ℕ} (T : Fin jT → Ω) (hT0 : ∀ i, T i ≠ 0)
    (hT1 : ∀ i, normValuation Ω (T i) < 1) (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val T (fun i => ‖T i‖₊))
    (K' : IntermediateField k Ω) (hK' : K' = adjoinTuple K T) (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) :
    ∃ C : ValuationChart (normValuation Ω) K', IsMonomialChartExtension κg C₀ A₂ T Φ C := by
  classical
  subst hK'
  obtain ⟨p, hp, hch, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain rfl : ringExpChar Ω = p := ringExpChar.eq Ω p
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  obtain ⟨D, hTpos, hΦ, hz⟩ := exists_monomialBasisChange C₀ T hT0 hT1 Φ
  have hGT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K T := ⟨hT0, fun P d => hG.2 P d⟩
  have hSp := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C₀
  have hKK₀ : K ≤ adjoinTuple K T := le_sup_left
  have huL : ∀ o, Sum.elim C₀.x T o ∈ adjoinTuple K T := by
    rintro (i | m)
    · exact hKK₀ (C₀.mem_of_mem_centerRing (C₀.x_mem i).1)
    · exact (le_sup_right : adjoin k (range T) ≤ adjoinTuple K T) (subset_adjoin k _ ⟨m, rfl⟩)
  have hx''K : ∀ j, D.shiftedSmallMonomial j ∈ adjoinTuple K T := fun j => D.shiftedSmallMonomial_mem hu huL j
  have hζK : ∀ l, D.unitMonomial l ∈ adjoinTuple K T := fun l => D.unitMonomial_mem hu huL l
  have hζ1 : ∀ l, normValuation Ω (D.unitMonomial l) = 1 := D.heq1
  have hx'' : ∀ j, normValuation Ω (D.shiftedSmallMonomial j) < 1 := fun j => by
    show ‖D.shiftedSmallMonomial j‖₊ < 1
    rw [← NNReal.coe_lt_coe]; simpa using D.norm_shiftedSmallMonomial_lt_one hu j
  have hux : ∀ (α : Fin C₀.r → ℤ) (β : Fin jT → ℤ), laurentMonomial (Sum.elim C₀.x T) (Sum.elim α β) = laurentMonomial C₀.x α * laurentMonomial T β :=
    fun α β => by rw [laurentMonomial_sum_eq_prod_mul_prod]; rfl
  have hζw : ∀ E : Fin D.c' → ℤ, normValuation Ω (∏ l, D.unitMonomial l ^ E l) = 1 := fun E => by
    rw [map_prod]; exact Finset.prod_eq_one fun l _ => by rw [map_zpow₀, hζ1, one_zpow]
  set s : Finset Ω := Finset.univ.image D.shiftedSmallMonomial with hs
  have hsc : (s : Set Ω) = range D.shiftedSmallMonomial := by simp [s]
  set R' := centerSubalgebra (normValuation Ω) (C₀.R ⊔ Algebra.adjoin k (range D.unitMonomial ∪ (s : Set Ω))) with hR'
  have hCR : C₀.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have hζR : ∀ l, D.unitMonomial l ∈ R' := fun l =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)))
  have hxR : ∀ j, D.shiftedSmallMonomial j ∈ R' := fun j =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (Or.inr (by rw [hsc]; exact ⟨j, rfl⟩))))
  have hR1 : ∀ f ∈ R', normValuation Ω f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C₀.valuation_le_one hf) (by
    rw [hsc]; rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩); exacts [(hζ1 l).le, (hx'' j).le]))
  have hi : ∀ f ∈ R', normValuation Ω f = 1 → f⁻¹ ∈ R' := fun f hf h => inv_mem_centerSubalgebra hf h
  have hζP : ∀ E : Fin D.c' → ℤ, ∏ l, D.unitMonomial l ^ E l ∈ R' := fun E =>
    prod_mem fun l _ => zpow_mem_of_inv_mem (hζR l) (hi _ (hζR l) (hζ1 l)) _
  have hFu : ∀ F : Subfield Ω, (∀ j, D.shiftedSmallMonomial j ∈ F) → (∀ l, D.unitMonomial l ∈ F) → ∀ o, Sum.elim C₀.x T o ∈ F := fun F h1 h2 o => by
    have := D.laurentMonomial_eq_prod_mul_prod hu (Pi.single o 1)
    rw [laurentMonomial_single] at this
    rw [this]; exact mul_mem (prod_mem fun j _ => zpow_mem (h1 j) _) (prod_mem fun l _ => zpow_mem (h2 l) _)
  have hKeq : adjoinTuple K T = K ⊔ adjoin k (range D.unitMonomial ∪ (s : Set Ω)) := by
    rw [hsc]
    refine le_antisymm (sup_le le_sup_left (adjoin_le_iff.2 ?_)) (sup_le le_sup_left (adjoin_le_iff.2 ?_))
    · rintro _ ⟨m, rfl⟩
      exact (le_sup_right : adjoin k _ ≤ _) (hFu (adjoin k (range D.unitMonomial ∪ range D.shiftedSmallMonomial)).toSubfield
        (fun j => subset_adjoin k _ (Or.inr ⟨j, rfl⟩)) (fun l => subset_adjoin k _ (Or.inl ⟨l, rfl⟩)) (Sum.inr m))
    · rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩); exacts [hζK l, hx''K j]
  have hrk : D.r' = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K T)) := by
    refine eq_rationalRank_restrict hx''K (D.multiplicativelyIndependentValues_shiftedSmallMonomial hu) fun f hf h0 => ?_
    obtain ⟨h, hh, hh0, β, e⟩ := exists_valuation_eq_mul_laurentMonomial_of_isGaussTuple hGT rfl hf h0
    obtain ⟨n, hn, α, hα⟩ := hSp h hh hh0
    refine ⟨n, hn, fun j => D.b.repr (Sum.elim α ((n : ℤ) • β)) (Sum.inl j), ?_⟩
    have h2 := congrArg (normValuation Ω) (D.laurentMonomial_eq_prod_mul_prod hu (Sum.elim α ((n : ℤ) • β)))
    rw [hux, map_mul, map_mul, hζw, mul_one, laurentMonomial_zsmul, map_zpow₀, zpow_natCast] at h2
    rw [e, map_mul, mul_pow, hα]; exact h2
  have hAppendResIndep : Desingularization.LogResolution.LocalMonomialization.IsResidueIntegral (normValuation Ω) (adjoinTuple K T) R' := by
    refine residueIntegral_sup_adjoin_of_isGaussTuple hGT rfl hR1 hi fun h hh β hβ => ?_
    have hh0 : h ≠ 0 := by rintro rfl; simp at hβ
    obtain ⟨n, hn, α, hα⟩ := hSp h hh hh0
    have hm0 := laurentMonomial_ne_zero C₀.monomialCoords_ne_zero α
    have hw1 : normValuation Ω (h ^ n / laurentMonomial C₀.x α) = 1 := by
      rw [map_div₀, map_pow, hα, div_self ((Valuation.ne_zero_iff _).2 hm0)]
    have e : (h * laurentMonomial T β) ^ n = h ^ n / laurentMonomial C₀.x α * laurentMonomial (Sum.elim C₀.x T) (Sum.elim α ((n : ℤ) • β)) := by
      rw [hux, laurentMonomial_zsmul, zpow_natCast, mul_pow]; field_simp
    have hγ1 : normValuation Ω (laurentMonomial (Sum.elim C₀.x T) (Sum.elim α ((n : ℤ) • β))) = 1 := by
      have := congrArg (normValuation Ω) e
      rw [map_pow, hβ, one_pow, map_mul, hw1, one_mul] at this
      exact this.symm
    refine IsResidueIntegral.of_pow hR1 hi hn ?_
    rw [e]
    refine IsResidueIntegral.mul hR1 hi ?_ (IsResidueIntegral.of_mem hR1 ?_)
    · obtain ⟨G, hG1, hG2, hG3⟩ := C₀.res_int _ (K.div_mem (pow_mem hh n)
        (prod_mem fun i _ => zpow_mem (C₀.mem_of_mem_centerRing (C₀.x_mem i).1) (α i))) hw1.le
      exact ⟨hw1.le, G, hG1, fun i => hCR (hG2 i), hG3⟩
    · rw [D.laurentMonomial_eq_prod_mul_prod hu]
      exact mul_mem (prod_mem fun j _ => by rw [hz _ hγ1 j, zpow_zero]; exact one_mem _) (hζP _)
  have hx1 : ∀ i, ‖C₀.x i‖ < 1 := fun i => by
    have := (C₀.x_mem i).2
    rw [GaussTupleEvaluation.normValuation_apply, ← NNReal.coe_lt_coe] at this
    simpa using this
  obtain ⟨C, hC, hxy, -, -⟩ := exists_chart_extension_of_isGaussTuple hw C₀ D.unitMonomial (isGaussTuple_unitMonomial C₀ hT0 hG D hu) hζ1 s D.shiftedSmallMonomial C₀.y R' hKeq rfl
    (fun z hz => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hx'' j).le)
    (fun j => ⟨hxR j, hx'' j⟩) (fun j => ⟨hCR (C₀.y_mem j).1, (C₀.y_mem j).2⟩)
    (fun z hz => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact MemIdealSpan.apply (z := Sum.elim D.shiftedSmallMonomial C₀.y) (Sum.inl j))
    (fun i => by
      rcases i with i | j
      · have hr : 0 < D.r' := by
          by_contra h0
          have h1 := D.one_le_sum_exponentSmall hu hx1 i
          haveI : IsEmpty (Fin D.r') := ⟨fun j => h0 (lt_of_le_of_lt (Nat.zero_le _) j.2)⟩
          simp at h1
        have := memIdealSpan_laurentMonomial_mul C₀.y hxR (D.shiftedSmallMonomial_ne_zero hu) (hζP (D.shiftedExponentUnit i)) (D.exponentSmall i) (D.hpos i) ⟨0, hr⟩
        show MemIdealSpan R' _ (C₀.x i)
        rw [D.coord_eq_prod_mul_prod hu i]; exact this
      · exact MemIdealSpan.apply (z := Sum.elim D.shiftedSmallMonomial C₀.y) (Sum.inr j))
    (D.multiplicativelyIndependentValues_shiftedSmallMonomial hu) hrk hAppendResIndep
    (isPBasisIn_sup_adjoin_of_isGaussTuple C₀ hGT rfl _ (by
        rintro (i | j | l)
        · exact hx''K i
        · exact hKK₀ (C₀.mem_of_mem_centerRing (C₀.y_mem j).1)
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
          · simpa using hKK₀ (C₀.mem_of_mem_centerRing (C₀.W_mem i))
          · simpa using hζK i)
      (by have := D.hrc; simp [ValuationChart.CoordinateIndex]; omega) fun F hF => by
        have h := hFu F (fun j => hF (.inl j)) fun l => by simpa using hF (.inr (.inr (Fin.natAdd C₀.s l)))
        refine ⟨?_, fun m => h (.inr m)⟩
        rintro (i | j | l)
        · exact h (.inl i)
        · exact hF (.inr (.inl j))
        · show C₀.W l ∈ F
          simpa using hF (.inr (.inr (Fin.castAdd D.c' l))))
  exact ⟨C, isMonomialChartExtension_of C₀ A₂ hA₂ hC₀ D hu C (by rw [hC, hR', hsc]) hxy hTpos Φ hΦ hz⟩

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
