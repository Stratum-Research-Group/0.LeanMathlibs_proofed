import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.InductiveReduction
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescent
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.AffineChartGluing
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem trdeg_eq_of_isIntegral {l K : IntermediateField k Ω} (hle : l ≤ K) (h : ∀ a ∈ K, IsIntegral l a) :
    Algebra.trdeg k l = Algebra.trdeg k K := by
  let _ : Algebra l K := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l K := (faithfulSMul_iff_algebraMap_injective l K).2 (algebraMap l K).injective
  let φ : K →ₐ[l] Ω := { K.val.toRingHom with commutes' := fun _ => rfl }
  have : Algebra.IsAlgebraic l K :=
    ⟨fun x => ((isIntegral_algHom_iff φ Subtype.val_injective).1 (h x x.2)).isAlgebraic⟩
  rw [← trdeg_add_eq k l (A := K), (trdeg_eq_zero : Algebra.trdeg l K = 0), add_zero]

theorem transcendental_of_trdeg {l : IntermediateField k Ω} {U : Ω} (hfin : Algebra.trdeg k l < Cardinal.aleph0)
    (h : Algebra.trdeg k (l ⊔ k⟮U⟯ : IntermediateField k Ω) = Algebra.trdeg k l + 1) : Transcendental l U := by
  intro halg
  have hle : l ⊔ k⟮U⟯ ≤ (algebraicClosure l Ω).restrictScalars k := by
    refine sup_le (fun x hx => ?_) ?_
    · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : l)
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_restrictScalars,
        mem_algebraicClosure_iff]
      exact halg
  have h2 := trdeg_eq_of_isIntegral (le_sup_left : l ≤ l ⊔ k⟮U⟯) fun a ha => by
    have := hle ha
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
    exact this.isIntegral
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hfin
  rw [← h2, hn] at h
  exact absurd (by exact_mod_cast h : n = n + 1) (by omega)

theorem hasSameRationalRankAndResidueTranscendenceDegree_henselization (hRS : ValuedFieldExtensions.RationalRankResidueTranscendenceDegreeBounds k Ω w) (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) {F E : IntermediateField k Ω}
    (hE : (E : Set Ω) = henselization w F) : HasSameRationalRankAndResidueTranscendenceDegree w F E := by
  have hFE : F ≤ E := fun x hx => by
    have := (hB F).2.1 hx
    rw [← hE] at this; exact this
  refine (hRS F E hFE).1 fun a ha h0 => ?_
  obtain ⟨c, hc, hlt⟩ := ((hB F).2.2.2 E hE).1 a ha h0
  exact ⟨c, isIntegral_algebraMap (R := F) (x := (⟨c, hc⟩ : F)), hlt⟩

def AffineChartConditions (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  (∀ l : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w l) → ∃ A, IsAffine w l A) ∧
  (∀ (l : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (U : Ω), IsAffine w l A → w U ≤ 1 →
    IsAffine w (l ⊔ k⟮U⟯) (A ⊔ Algebra.adjoin (valuationRing k w) {U})) ∧
  (∀ (K : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω), IsAffine w K A → Algebra.EssFiniteType k K) ∧
  (∀ (A : Subalgebra (valuationRing k w) Ω) (U g : Ω), g ∈ A ⊔ Algebra.adjoin (valuationRing k w) {U} →
    ∃ G : Polynomial Ω, (∀ i, G.coeff i ∈ A) ∧ G.eval U = g) ∧
  (∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (a b : Ω), C.monomial a → C.monomial b → C.monomial (a / b))

theorem exists_small {K : IntermediateField k Ω} (hK : IsValuedFunctionFieldOverGround k (restrict w K)) :
    ∃ c : k, 0 < w (algebraMap k Ω c) ∧ w (algebraMap k Ω c) < 1 := by
  obtain ⟨t, h0, h1⟩ := hK.2.1.2.1
  have h0' : w (algebraMap k Ω t) ≠ 0 := h0
  have h1' : w (algebraMap k Ω t) ≠ 1 := h1
  rcases lt_or_gt_of_ne h1' with h | h
  · exact ⟨t, pos_iff_ne_zero.2 h0', h⟩
  · refine ⟨t⁻¹, ?_, ?_⟩
    · rw [map_inv₀, map_inv₀]; exact inv_pos.2 (pos_iff_ne_zero.2 h0')
    · rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h

theorem affine_le {l : IntermediateField k Ω} {A : Subalgebra (valuationRing k w) Ω} (hA : IsAffine w l A) {f : Ω} (hf : f ∈ A) :
    f ∈ l := (hA.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩

theorem exists_list_of_roots (hL : AffineChartConditions k Ω w) {l : IntermediateField k Ω} {U : Ω}
    {A A₀ : Subalgebra (valuationRing k w) Ω} (hA : IsAffine w l A) (hA₀ : IsAffine w (l ⊔ k⟮U⟯) A₀)
    (hAA : A₀ = A ⊔ Algebra.adjoin (valuationRing k w) {U}) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ l ⊔ k⟮U⟯ ∧ ψ ≠ 0) :
    ∃ φ : Finset (Polynomial Ω), CoefficientFamily l φ ∧ LeadingTermNeZero φ ∧
      ∀ C : MonomialChart w (l ⊔ k⟮U⟯), (∀ P ∈ φ, C.monomial (P.eval U)) → ∀ ψ ∈ Ψ, C.monomial ψ := by
  classical
  induction Ψ using Finset.induction_on with
  | empty =>
    exact ⟨∅, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp), fun _ _ ψ h => absurd h (by simp)⟩
  | insert ψ Ψ hnot ih =>
    obtain ⟨φ, hφc, hφ0, hφ⟩ := ih fun χ hχ => hΨ χ (Finset.mem_insert_of_mem hχ)
    obtain ⟨hψL, hψ0⟩ := hΨ ψ (Finset.mem_insert_self ψ Ψ)
    obtain ⟨g, hg, h, hh, rfl⟩ := (hA₀.2.2 ψ).1 hψL
    have hh0 : h ≠ 0 := by rintro rfl; simp at hψ0
    have hg0 : g ≠ 0 := by rintro rfl; simp at hψ0
    rw [hAA] at hg hh
    obtain ⟨G, hGc, rfl⟩ := hL.2.2.2.1 A U g hg
    obtain ⟨H, hHc, rfl⟩ := hL.2.2.2.1 A U h hh
    have hG0 : G ≠ 0 := by rintro rfl; simp at hg0
    have hH0 : H ≠ 0 := by rintro rfl; simp at hh0
    refine ⟨insert G (insert H φ), ?_, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact fun i => affine_le hA (hGc i)
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact fun i => affine_le hA (hHc i)
      · exact hφc P hP
    · intro P hP
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact hG0
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact hH0
      · exact hφ0 P hP
    · intro C hm χ hχ
      rcases Finset.mem_insert.1 hχ with rfl | hχ
      · exact hL.2.2.2.2 _ C _ _ (hm G (Finset.mem_insert_self _ _))
          (hm H (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact hφ C (fun P hP => hm P (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hP))) χ hχ

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.AffineChartGluing

namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.AffineChartGluing

theorem exists_semistable_reduction {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hc : ReducedPart k Ω w) (hO : LocalUniformization.LocalUniformizationOfDimensionOne k Ω w)
    (hH : ValuationCharts.IsHenselizationInvariant k Ω w) (hL : AffineChartConditions k Ω w) (hRS : ValuedFieldExtensions.RationalRankResidueTranscendenceDegreeBounds k Ω w)
    (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) : LocalUniformization.SemistableModelExists k Ω w := by
  intro K l T hK hT hE
  obtain ⟨hlft, htr, hhens, hr, hs⟩ := hT
  set L := (l ⊔ k⟮T⟯ : IntermediateField k Ω) with hLdef
  obtain ⟨E, hE'⟩ := (hB K).1
  have hEL : (E : Set Ω) = henselization w L := hE'.trans hhens.symm
  have hRSK := hasSameRationalRankAndResidueTranscendenceDegree_henselization hRS hB hE'
  have hRSL := hasSameRationalRankAndResidueTranscendenceDegree_henselization hRS hB hEL
  have hKE : K ≤ E := fun x hx => by
    have := (hB K).2.1 hx; rw [← hE'] at this; exact this
  have hLE : L ≤ E := fun x hx => by
    have := (hB L).2.1 hx; rw [← hEL] at this; exact this
  have htrK := trdeg_eq_of_isIntegral hKE fun a ha =>
    (show a ∈ henselization w K by rw [← hE']; exact ha).1.isIntegral
  have htrL := trdeg_eq_of_isIntegral hLE fun a ha =>
    (show a ∈ henselization w L by rw [← hEL]; exact ha).1.isIntegral
  have htrLl : Algebra.trdeg k L = Algebra.trdeg k l + 1 := by rw [htrL, ← htrK, ← htr]
  have hfin : Algebra.trdeg k l < Cardinal.aleph0 := by
    have := hlft; exact trdeg_lt_aleph0 k l
  obtain ⟨c₀, hc0, hc1⟩ := exists_small hK
  set c : Ω := algebraMap k Ω c₀ with hcdef
  have hcl : c ∈ l := l.algebraMap_mem c₀
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w c ^ n * w T < 1 := by
    rcases eq_or_ne (w T) 0 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 h0)) hc1
      refine ⟨n, ?_⟩
      calc w c ^ n * w T < (w T)⁻¹ * w T := mul_lt_mul_of_pos_right hn (pos_iff_ne_zero.2 h0)
        _ = 1 := inv_mul_cancel₀ h0
  have hc0' : c ≠ 0 := fun h => by rw [h, map_zero] at hc0; exact lt_irrefl _ hc0
  have hU1 : w (c ^ n * T) < 1 := by rw [map_mul, map_pow]; exact hn
  have hLU : (l ⊔ k⟮c ^ n * T⟯ : IntermediateField k Ω) = L := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [adjoin_simple_le_iff]
      exact mul_mem (pow_mem ((le_sup_left : l ≤ L) hcl) n)
        ((le_sup_right : k⟮T⟯ ≤ L) (mem_adjoin_simple_self k T))
    · refine sup_le le_sup_left ?_
      rw [adjoin_simple_le_iff]
      have hmem : c ^ n * T / c ^ n ∈ (l ⊔ k⟮c ^ n * T⟯ : IntermediateField k Ω) :=
        div_mem ((le_sup_right : k⟮c ^ n * T⟯ ≤ _) (mem_adjoin_simple_self k _))
          (pow_mem ((le_sup_left : l ≤ _) hcl) n)
      rwa [mul_div_cancel_left₀ T (pow_ne_zero n hc0')] at hmem
  have hUtr : Transcendental l (c ^ n * T) := transcendental_of_trdeg hfin (by rw [hLU]; exact htrLl)
  have hvl : IsValuedFunctionFieldOverGround k (restrict w l) := ⟨hlft, hK.2.1, ⟨⟨c, hcl⟩, hc0.ne', hc1.ne⟩⟩
  have hSame : HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮c ^ n * T⟯) := by
    rw [hLU]; exact ⟨hr.trans (hRSK.1.trans hRSL.1.symm), hs.trans (hRSK.2.trans hRSL.2.symm)⟩
  have hst : StandardForm w l (c ^ n * T) := ⟨hvl, hUtr, hSame, Or.inl hU1⟩
  obtain ⟨A, hA'⟩ := hL.1 l hvl
  have hA₀ := hL.2.1 l A (c ^ n * T) hA' hU1.le
  have hEU : LocalUniformizationAbove w (l ⊔ k⟮c ^ n * T⟯) := by
    refine (hO _).1 _ hA₀ fun Ψ hΨ => ?_
    obtain ⟨φ, hφc, hφ0, hφ⟩ := exists_list_of_roots hL hA' hA₀ rfl Ψ hΨ
    obtain ⟨C, hgood, -⟩ := hc l _ φ hE hst hφ0 hφc 0 ⟨fun i => by simp, by simp⟩ _ rfl A hA' ∅ (by simp)
    exact ⟨C, hgood.1, hφ C hgood.2.2.1⟩
  have hfL := hL.2.2.1 _ _ hA₀
  rw [hLU] at hEU hfL
  exact hH L K hfL hK.1 hhens hEU

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
