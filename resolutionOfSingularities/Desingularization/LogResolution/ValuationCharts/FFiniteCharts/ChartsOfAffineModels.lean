import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ToricRefinement
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness

theorem hasPDegree_of_ringEquiv {p : ℕ} {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {n : ℕ} (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p R n) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p S n := by
  obtain ⟨t, ht⟩ := h
  have key : ∀ a : (Fin n → Fin p) → R, e (∑ I, pMonomial p t I * a I ^ p) = ∑ I, pMonomial p (e ∘ t) I * e (a I) ^ p := by
    intro a; simp [pMonomial]
  refine ⟨e ∘ t, fun f => ?_⟩
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), by show f = _; rw [← key, ← ha, e.apply_symm_apply], fun b hb => ?_⟩
  have := hu (fun I => e.symm (b I)) (e.injective (by rw [key]; simpa using hb))
  funext I; rw [← this]; simp

theorem isFrobeniusFinite_of_surjective {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S] [CharP R p] [CharP S p] (φ : R →+* S)
    (hφ : Function.Surjective φ) (h : IsFrobeniusFinite p R) : IsFrobeniusFinite p S := by
  have h1 : (φ.comp (frobenius R p)).Finite := (RingHom.Finite.of_surjective φ hφ).comp h
  have h2 : φ.comp (frobenius R p) = (frobenius S p).comp φ := by ext x; simp [frobenius_def]
  rw [h2] at h1
  exact RingHom.Finite.of_comp_finite h1

theorem existsChartOfAffine_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsChartOfAffine k Ω w := by
  obtain rfl : ringExpChar Ω = p := ringExpChar.eq Ω p
  classical
  intro κ K B r c x y hB hx hy hmax hvi hr hint hdim
  have := isLocalRing_centerSubalgebra hB.2.1
  have := charP_subalgebra (centerSubalgebra w B)
  have := isNoetherianRing_centerSubalgebra hk hB
  have hm : ∀ f : centerSubalgebra w B, f ∈ IsLocalRing.maximalIdeal (centerSubalgebra w B) ↔ w (f : Ω) < 1 := fun f => mem_nonunits_centerSubalgebra_iff hB.2.1 f
  let z : Fin r ⊕ Fin c → centerSubalgebra w B := fun i => ⟨Sum.elim x y i, by rcases i with i | j; exacts [(hx i).1, (hy j).1]⟩
  have hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (centerSubalgebra w B) := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      refine (hm _).2 ?_
      rcases i with i | j; exacts [(hx i).2, (hy j).2]
    · intro f hf
      exact (memIdealSpan_iff_mem_span (fun i => (z i).2) f).1 (hmax f f.2 ((hm f).1 hf))
  have hreg : IsRegularLocalRing (centerSubalgebra w B) := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    rw [hdim, ← hspan]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := centerSubalgebra w B) (Set.finite_range z)
    have h2 : (Set.range z).ncard ≤ r + c := by
      simpa using Set.ncard_image_le (f := z) (s := Set.univ)
    exact_mod_cast h1.trans h2
  have : CharP (IsLocalRing.ResidueField (centerSubalgebra w B)) (ringExpChar Ω) :=
    CharP.of_ringHom_of_ne_zero (IsLocalRing.residue (centerSubalgebra w B)) _ (Fact.out : (ringExpChar Ω).Prime).ne_zero
  have hF := isFrobeniusFinite_centerSubalgebra_of_isAffineModel hk hB
  obtain ⟨m, tk, htk⟩ := (PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (ringExpChar Ω) _
    (isFrobeniusFinite_of_surjective (IsLocalRing.residue (centerSubalgebra w B)) IsLocalRing.residue_surjective hF)).1
  choose W hW using fun l => IsLocalRing.residue_surjective (R := centerSubalgebra w B) (tk l)
  have hRK : ∀ f ∈ centerSubalgebra w B, f ∈ K := fun f hf => centerSubalgebra_le_toSubalgebra hB.le_toSubalgebra hf
  have hD : HasPDegree K (r + c + m) := by
    have h1 := ResiduePIndependence.pDegreeFractionRingRegularLocal (p := ringExpChar Ω) (centerSubalgebra w B) hreg hF (r + c) m hdim ⟨tk, htk⟩
    letI : Algebra (centerSubalgebra w B) K := (Subalgebra.inclusion (T := K.toSubalgebra) hRK).toRingHom.toAlgebra
    have hc : ∀ f : centerSubalgebra w B, ((algebraMap (centerSubalgebra w B) K f : K) : Ω) = f := fun _ => rfl
    have : FaithfulSMul (centerSubalgebra w B) K := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
      Subtype.ext (by rw [← hc, h, hc])
    have : IsFractionRing (centerSubalgebra w B) K := IsFractionRing.of_field _ _ fun f => by
      obtain ⟨g, hg, h, hh, e⟩ := (hB.2.2 f).1 f.2
      exact ⟨⟨g, le_centerSubalgebra B hg⟩, ⟨h, le_centerSubalgebra B hh⟩, Subtype.ext (by rw [IntermediateField.coe_div, hc, hc]; exact e)⟩
    exact hasPDegree_of_ringEquiv (FractionRing.algEquiv (centerSubalgebra w B) K).toRingEquiv h1
  have hres : ∀ a : (Fin m → Fin (ringExpChar Ω)) → centerSubalgebra w B,
      IsLocalRing.residue _ (∑ I, pMonomial (ringExpChar Ω) W I * a I ^ ringExpChar Ω) =
        ∑ I, pMonomial (ringExpChar Ω) tk I * IsLocalRing.residue _ (a I) ^ ringExpChar Ω := by
    intro a; simp [pMonomial, hW]
  obtain ⟨C, h1, h2, -⟩ := exists_valuationChart_centerSubalgebra_eq hk hB (W := fun l => W l) hx hy (fun l => (W l).2) hmax hvi hr
    (fun f hf => by
      obtain ⟨b, hb, -⟩ := htk (IsLocalRing.residue _ ⟨f, hf⟩)
      choose a ha using fun I => IsLocalRing.residue_surjective (R := centerSubalgebra w B) (b I)
      refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
      rw [← coe_sum_pMonomial_mul_pow]
      refine (hm (⟨f, hf⟩ - _)).1 ((IsLocalRing.residue_eq_zero_iff _).1 ?_)
      rw [map_sub, hres, hb]; simp [ha])
    (fun g hg hv I => by
      have h0 := (IsLocalRing.residue_eq_zero_iff _).2 ((hm (∑ I, pMonomial (ringExpChar Ω) W I *
        (⟨g I, hg I⟩ : centerSubalgebra w B) ^ ringExpChar Ω)).2 (by rw [coe_sum_pMonomial_mul_pow]; exact hv))
      rw [hres] at h0
      exact (hm ⟨g I, hg I⟩).1 ((IsLocalRing.residue_eq_zero_iff _).1 (PBasisComponents.isPIndependent_of_isPBasis _ htk _ h0 I))) hint hD
  exact ⟨C, (isCenterOfFiniteType_iff C κ).2 ⟨B, hB, h1⟩, h1, h2⟩

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isDominatedBy_of_isMonomial_denominators {K : IntermediateField k Ω} (C₁ C : ValuationChart w K) {B₁ A : Subalgebra k Ω} (t : Finset Ω)
    (hR₁ : C₁.R = centerSubalgebra w B₁) (hA : A = B₁ ⊔ Algebra.adjoin k (t : Set Ω)) (hCA : C.HasMonomialDenominators A)
    (hfr : ∀ g ∈ t, ∃ a ∈ B₁, ∃ b ∈ B₁, (b ≠ 0 → C.IsMonomial b) ∧ g = a / b)
    (hx : ∀ i, C.IsMonomial (C₁.x i)) : C₁.IsDominatedBy C := by
  have hB₁R : B₁ ≤ C₁.R := hR₁ ▸ le_centerSubalgebra B₁
  have hB₁C : B₁ ≤ C.R := (hA ▸ (le_sup_left : B₁ ≤ B₁ ⊔ Algebra.adjoin k (t : Set Ω))).trans hCA.1
  have h1 : C₁.R ≤ C.R := by
    rw [hR₁, ← C.centerSubalgebra_centerRing]; exact centerSubalgebra_mono hB₁C
  obtain ⟨D, hD0, hD⟩ := C.exists_subalgebra_hasMonomialDenIn C₁.R
  have hAD : A ≤ D := by
    rw [hA]
    refine sup_le (fun g hg => hD0 (hB₁R hg)) (Algebra.adjoin_le fun g hg => (hD g).2 ?_)
    obtain ⟨a, ha, b, hb, hbm, rfl⟩ := hfr g hg
    by_cases hb0 : b = 0
    · rw [hb0, div_zero]; exact ValuationChart.HasMonomialDenIn.of_mem C₁.R.zero_mem
    · exact ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (hB₁R ha)) (ValuationChart.HasMonomialDenIn.of_mem (hB₁R hb)) (hbm hb0)
  exact ⟨ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn hCA h1 fun g hg => (hD g).1 (hAD hg), hx⟩

theorem rationalRank_restrict_eq_zero {K : IntermediateField k Ω} (htr : ∀ f ∈ K, f ≠ 0 → w f = 1) :
    Desingularization.rationalRank (Desingularization.restrict w K) = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro m ⟨x, hx⟩
  by_contra hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by omega)
  set i : Fin m := ⟨0, hm'⟩
  have h1 : Desingularization.restrict w K (x i) = 1 := by
    simp only [Desingularization.restrict, Valuation.comap_apply]
    exact htr _ (x i).2 (fun h => hx.1 i (Subtype.ext h))
  have := hx.2 (Pi.single i 1) (by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [h1])
  simpa using congrFun this i

end

theorem localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hDG : ChartGroundedOfDenOverOrLE k Ω w) : LocalUniformizationIffMonomialCharts k Ω w := by
  have hw := valuation_algebraMap_eq_one_of_ne_zero (w := w) hk p
  have hT := existsToricRefinement_of_charP (w := w) p hk
  classical
  intro κ K
  refine ⟨fun A₀ hA₀ H => ?_, fun hE C₁ C₂ hG₁ hG₂ => ?_⟩
  · intro A hA Ψ hΨ
    obtain ⟨t₀, ht₀⟩ := hA₀.exists_finset_eq_adjoin_union
    obtain ⟨t, ht⟩ := hA.exists_finset_eq_adjoin_union
    have htA : ∀ g ∈ t, g ∈ A := fun g hg => ht ▸ Algebra.subset_adjoin (Or.inr hg)
    have hAK : A ≤ K.toSubalgebra := hA.le_toSubalgebra
    have hfr : ∀ g ∈ t₀, ∃ a ∈ A, ∃ b ∈ A, g = a / b := fun g hg =>
      (hA.2.2 g).1 (hA₀.le_toSubalgebra (ht₀ ▸ Algebra.subset_adjoin (Or.inr hg)))
    choose! fa hfa fb hfb hg using hfr
    set Ψ' : Finset Ω := (Ψ ∪ t₀.image fb ∪ t).filter (· ≠ 0) with hΨ'def
    have hΨ' : ∀ ψ ∈ Ψ', ψ ∈ K ∧ ψ ≠ 0 := by
      intro ψ hψ
      rw [hΨ'def, Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_image] at hψ
      refine ⟨?_, hψ.2⟩
      rcases hψ.1 with (h | ⟨g, hg, rfl⟩) | h
      · exact (hΨ ψ h).1
      · exact hAK (hfb g hg)
      · exact hAK (htA _ h)
    have hmem : ∀ ψ, ψ ≠ 0 → (ψ ∈ Ψ ∨ (∃ g ∈ t₀, fb g = ψ) ∨ ψ ∈ t) → ψ ∈ Ψ' := by
      intro ψ h0 h
      rw [hΨ'def, Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, h0⟩
      rcases h with h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    obtain ⟨C, hCA₀, hCm⟩ := H Ψ' hΨ'
    obtain ⟨C', hLE, hS, -⟩ := hT K C Ψ' hCm
    suffices hd : C'.HasMonomialDenominators A from ⟨C', (hDG κ K C').1 A hA hd, hd, fun ψ hψ => hS ψ (hmem ψ (hΨ ψ hψ).2 (Or.inl hψ))⟩
    have hAR : A ≤ C'.R := by
      rw [ht]
      refine Algebra.adjoin_le fun g hg => ?_
      rcases hg with hg | hg
      · exact hLE.centerRing_le (hCA₀.1 (hA₀.ground_subset g hg))
      by_cases h0 : g = 0
      · rw [h0]; exact C'.R.zero_mem
      · exact (hS g (hmem g h0 (Or.inr (Or.inr hg)))).2.1 (hA.2.1 g (htA g hg))
    obtain ⟨D, hD0, hD⟩ := C'.exists_subalgebra_hasMonomialDenIn A
    have hA₀D : A₀ ≤ D := by
      rw [ht₀]
      refine Algebra.adjoin_le fun g hg' => (hD g).2 ?_
      rcases hg' with hg' | hg'
      · exact ValuationChart.HasMonomialDenIn.of_mem (hA.ground_subset g hg')
      rw [hg g hg']
      by_cases hb0 : fb g = 0
      · rw [hb0, div_zero]; exact ValuationChart.HasMonomialDenIn.of_mem A.zero_mem
      · exact ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (hfa g hg')) (ValuationChart.HasMonomialDenIn.of_mem (hfb g hg'))
          (hS _ (hmem _ hb0 (Or.inr (Or.inl ⟨g, hg', rfl⟩)))).1
    exact ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn (hCA₀.of_isDominatedBy hLE) hAR fun g hg => (hD g).1 (hA₀D hg)
  · obtain ⟨B₁, hB₁, hR₁⟩ := (isCenterOfFiniteType_iff C₁ κ).1 hG₁
    obtain ⟨B₂, hB₂, hR₂⟩ := (isCenterOfFiniteType_iff C₂ κ).1 hG₂
    obtain ⟨t₁, ht₁⟩ := hB₁.exists_finset_eq_adjoin_union
    obtain ⟨t₂, ht₂⟩ := hB₂.exists_finset_eq_adjoin_union
    have hsup : ∀ {B B' : Subalgebra k Ω} {t : Finset Ω}, (∀ c ∈ κ, c ∈ B) → B' = Algebra.adjoin k ((κ : Set Ω) ∪ ↑t) →
        B ⊔ B' = B ⊔ Algebra.adjoin k (t : Set Ω) := by
      intro B B' t h1 h2
      rw [h2, Algebra.adjoin_union, ← sup_assoc, sup_eq_left.2 (Algebra.adjoin_le h1 : Algebra.adjoin k (κ : Set Ω) ≤ B)]
    have hAK : B₁ ⊔ B₂ ≤ K.toSubalgebra := sup_le hB₁.le_toSubalgebra hB₂.le_toSubalgebra
    have hA : IsAffineModel κ w K (B₁ ⊔ B₂) := by
      refine ⟨⟨fun c hc => (le_sup_left : B₁ ≤ _) (hB₁.ground_subset c hc), hB₁.1.2.1, t₁ ∪ t₂, by
        rw [hsup hB₁.ground_subset ht₂, ht₁, ← Algebra.adjoin_union, Finset.coe_union, Set.union_assoc]⟩, fun f hf => (sup_le (c := AdjoinFractions.integerSubalgebra hw) (fun g hg => hB₁.2.1 g hg)
        (fun g hg => hB₂.2.1 g hg)) hf, fun f => ⟨fun hf => ?_, ?_⟩⟩
      · obtain ⟨g, hg, h, hh, rfl⟩ := (hB₁.2.2 f).1 hf
        exact ⟨g, (le_sup_left : B₁ ≤ _) hg, h, (le_sup_left : B₁ ≤ _) hh, rfl⟩
      · rintro ⟨g, hg, h, hh, rfl⟩
        exact div_mem (hAK hg) (hAK hh)
    have f₁ : ∀ g ∈ t₂, ∃ a ∈ B₁, ∃ b ∈ B₁, g = a / b := fun g hg =>
      (hB₁.2.2 g).1 (hB₂.le_toSubalgebra (ht₂ ▸ Algebra.subset_adjoin (Or.inr hg)))
    have f₂ : ∀ g ∈ t₁, ∃ a ∈ B₂, ∃ b ∈ B₂, g = a / b := fun g hg =>
      (hB₂.2.2 g).1 (hB₁.le_toSubalgebra (ht₁ ▸ Algebra.subset_adjoin (Or.inr hg)))
    choose! a₁ ha₁ b₁ hb₁ he₁ using f₁
    choose! a₂ ha₂ b₂ hb₂ he₂ using f₂
    set Ψ : Finset Ω := (Finset.univ.image C₁.x ∪ Finset.univ.image C₂.x ∪ t₂.image b₁ ∪ t₁.image b₂).filter
      (· ≠ 0) with hΨdef
    have hmem : ∀ ψ, ψ ≠ 0 → ((∃ i, C₁.x i = ψ) ∨ (∃ i, C₂.x i = ψ) ∨ (∃ g ∈ t₂, b₁ g = ψ) ∨
        (∃ g ∈ t₁, b₂ g = ψ)) → ψ ∈ Ψ := by
      intro ψ h0 h
      simp only [hΨdef, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, h0⟩
      rcases h with h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    have hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0 := by
      intro ψ hψ
      simp only [hΨdef, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hψ
      refine ⟨?_, hψ.2⟩
      rcases hψ.1 with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩
      · exact C₁.mem_of_mem_centerRing (C₁.x_mem i).1
      · exact C₂.mem_of_mem_centerRing (C₂.x_mem i).1
      · exact hB₁.le_toSubalgebra (hb₁ g hg)
      · exact hB₂.le_toSubalgebra (hb₂ g hg)
    obtain ⟨C, hCG, hCA, hCS⟩ := hE (B₁ ⊔ B₂) hA Ψ hΨ
    refine ⟨C, hCG, isDominatedBy_of_isMonomial_denominators C₁ C t₂ hR₁ (hsup hB₁.ground_subset ht₂) hCA (fun g hg => ⟨a₁ g, ha₁ g hg, b₁ g, hb₁ g hg,
        fun h0 => (hCS _ (hmem _ h0 (Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩))))).1, he₁ g hg⟩)
        (fun i => (hCS _ (hmem _ (C₁.monomialCoords_ne_zero i) (Or.inl ⟨i, rfl⟩))).1),
      isDominatedBy_of_isMonomial_denominators C₂ C t₁ hR₂ (by rw [sup_comm]; exact hsup hB₂.ground_subset ht₁) hCA (fun g hg => ⟨a₂ g, ha₂ g hg, b₂ g, hb₂ g hg,
        fun h0 => (hCS _ (hmem _ h0 (Or.inr (Or.inr (Or.inr ⟨g, hg, rfl⟩))))).1, he₂ g hg⟩)
        (fun i => (hCS _ (hmem _ (C₂.monomialCoords_ne_zero i) (Or.inr (Or.inl ⟨i, rfl⟩)))).1)⟩

theorem localUniformizationOfTrivialValuation_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : LocalUniformizationOfTrivialValuation k Ω w := by
  intro κ K _ htr A hAff Ψ hΨ
  have hAK : A ≤ K.toSubalgebra := hAff.le_toSubalgebra
  have hctr : ∀ f, f ∈ centerSubalgebra w A ↔ f ∈ K := by
    intro f; constructor
    · rintro ⟨g, hg, h, hh, -, rfl⟩; exact div_mem (hAK hg) (hAK hh)
    · intro hf
      obtain ⟨g, hg, h, hh, rfl⟩ := (hAff.2.2 f).1 hf
      by_cases h0 : h = 0
      · rw [h0, div_zero]; exact zero_mem _
      · exact ⟨g, hg, h, hh, htr h (hAK hh) h0, rfl⟩
  have hr0 := rationalRank_restrict_eq_zero (w := w) htr
  have hmax : ∀ f ∈ centerSubalgebra w A, w f < 1 →
      MemIdealSpan (centerSubalgebra w A) (Sum.elim (Fin.elim0 : Fin 0 → Ω) (Fin.elim0 : Fin 0 → Ω)) f := by
    intro f hf h1
    by_cases h0 : f = 0
    · rw [h0]; exact MemIdealSpan.zero
    · exact absurd (htr f ((hctr f).1 hf) h0) (ne_of_lt h1)
  have hdim : ringKrullDim (centerSubalgebra w A) = (0 + 0 : ℕ) := by
    have hF : IsField (centerSubalgebra w A) := ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha =>
      ((isUnit_centerSubalgebra_iff hAff.2.1 a).2 (htr _ ((hctr _).1 a.2) fun h => ha (Subtype.ext h))).exists_right_inv⟩
    exact ringKrullDim_eq_zero_of_isField hF
  obtain ⟨C, hG, hCR, -⟩ := existsChartOfAffine_of_charP p hk κ K A 0 0 Fin.elim0 Fin.elim0 hAff (fun i => i.elim0) (fun j => j.elim0)
    hmax ⟨fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩ hr0.symm
    (fun f hf _ => ⟨X - C f, monic_X_sub_C f, fun i => by
      rw [coeff_sub, coeff_X, coeff_C]
      refine sub_mem ?_ ?_ <;> split_ifs
      exacts [one_mem _, zero_mem _, (hctr f).2 hf, zero_mem _], by simp⟩) hdim
  refine ⟨C, hG, ⟨hCR ▸ le_centerSubalgebra A, ?_⟩, fun ψ hψ => ?_⟩
  · intro f hf
    rw [hCR] at hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
    have h0 : h ≠ 0 := fun h0 => by simp [h0] at h1
    refine ⟨h, hh, C.isMonomial_of_valuation_eq_one (hCR ▸ le_centerSubalgebra A hh) h1, ?_⟩
    rw [div_mul_cancel₀ _ h0]; exact hg
  · obtain ⟨hψK, hψ0⟩ := hΨ ψ hψ
    have h1 := htr ψ hψK hψ0
    have hR : ψ ∈ C.R := hCR ▸ (hctr ψ).2 hψK
    exact ⟨C.isMonomial_of_valuation_eq_one hR h1, fun _ => hR, fun h => absurd h1 (ne_of_lt h)⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
