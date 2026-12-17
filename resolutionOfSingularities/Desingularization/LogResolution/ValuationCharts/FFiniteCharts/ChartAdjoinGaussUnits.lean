import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTupleChartExtension
import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}


theorem isGaussTuple_fin_zero (K : IntermediateField k Ω) : IsGaussTuple w K (Fin.elim0 : Fin 0 → Ω) := by
  refine ⟨fun i => i.elim0, fun P d => ?_⟩
  obtain rfl : d = 0 := Subsingleton.elim _ _
  rw [MvPolynomial.eq_C_of_isEmpty P]
  simp

theorem exists_basis_multiplicativelyIndependentValues_laurentMonomial (ι : Type) [Fintype ι] (u : ι → Ω) (hu : ∀ i, u i ≠ 0) (S : Finset (ι → ℤ)) (hS : ∀ a ∈ S, w (laurentMonomial u a) < 1) :
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      Desingularization.MultiplicativelyIndependentValues w (fun j : Fin r => laurentMonomial u (b (.inl j))) ∧ (∀ j, w (laurentMonomial u (b (.inl j))) < 1) ∧
      (∀ l, w (laurentMonomial u (b (.inr l))) = 1) ∧ (∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)) ∧
      (∀ a, w (laurentMonomial u a) = 1 → ∀ j, b.repr a (.inl j) = 0) ∧
      ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a) :=
  Desingularization.LogResolution.LocalUniformizationCharts.existsMonomialBasis_of_existsPositiveLatticeBasis (Desingularization.LogResolution.LocalUniformizationCharts.existsPositiveLatticeBasis_of_perronPositiveBasis Desingularization.LogResolution.LocalUniformizationCharts.perronPositiveBasis) ι u hu S hS

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents in
theorem exists_isPBasis_coords {K : IntermediateField k Ω} (C : ValuationChart w K) :
    ∃ t : Fin (Fintype.card C.CoordinateIndex) → K, Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) t ∧ ∀ i, ∃ j, (t i : Ω) = C.coords j := by
  classical
  have h := (isPBasisIn_iff_isPBasis (ringExpChar Ω) (fun i : C.CoordinateIndex => (⟨C.coords i, C.mem_of_mem_centerRing (C.coords_mem i)⟩ : K))).1 C.pb
  exact ⟨_, isPBasis_comp_equiv_symm (ringExpChar Ω) (Fintype.equivFin _) h, fun i => ⟨_, rfl⟩⟩

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents in
theorem isPBasisIn_sup_adjoin_of_isGaussTuple {K K' : IntermediateField k Ω} (C : ValuationChart w K) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple w K a)
    (hK' : K' = K ⊔ adjoin k (Set.range a)) {ι : Type} [Fintype ι] [DecidableEq ι] (t' : ι → Ω) (ht' : ∀ j, t' j ∈ K')
    (hc : Fintype.card ι = Fintype.card C.CoordinateIndex + N)
    (hF : ∀ F : Subfield Ω, (∀ j, t' j ∈ F) → (∀ i, C.coords i ∈ F) ∧ ∀ i, a i ∈ F) : IsPBasisIn (ringExpChar Ω) K' t' := by
  have hle : K ≤ K' := hK' ▸ le_sup_left
  have ha : ∀ i, a i ∈ K' := fun i => hK' ▸ (le_sup_right : adjoin k (Set.range a) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  haveI : CharP K' (ringExpChar Ω) := (RingHom.charP_iff_charP K'.val.toRingHom (ringExpChar Ω)).2 inferInstance
  obtain ⟨t, ht, htt⟩ := exists_isPBasis_coords C
  have h1 := (isPBasis_append_and_isThick_iff_of_isGaussTuple (ringExpChar Ω) hG hK' hle ha t ht).1
  let τ : ι → K' := fun j => ⟨t' j, ht' j⟩
  let V := Submodule.span (frobeniusFieldRange (ringExpChar Ω) K') (Set.range (pMonomial (ringExpChar Ω) τ))
  let F₀ : Subfield K' :=
    { carrier := V, mul_mem' := fun h h' => mul_mem_span_pMonomial (ringExpChar Ω) τ h h',
      one_mem' := mem_span_pMonomial_of_mem_frobeniusFieldRange (ringExpChar Ω) τ (one_mem _)
      add_mem' := fun h h' => V.add_mem h h', zero_mem' := V.zero_mem, neg_mem' := fun h => V.neg_mem h
      inv_mem' := fun _ h => inv_mem_span_pMonomial (ringExpChar Ω) τ h }
  obtain ⟨h2, h3⟩ := hF (F₀.map K'.val.toRingHom) fun j => ⟨τ j, mem_span_pMonomial (ringExpChar Ω) τ j, rfl⟩
  have hback : ∀ x : K', (x : Ω) ∈ F₀.map K'.val.toRingHom → x ∈ V := by
    rintro x ⟨y, hy, e⟩
    rw [← (Subtype.ext e : y = x)]; exact hy
  refine (isPBasisIn_iff_isPBasis (ringExpChar Ω) τ).2 (isPBasis_of_mem_span_pMonomial_of_card_eq (ringExpChar Ω) h1 τ (by simp [hc]) fun i => hback _ ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    obtain ⟨j, hj⟩ := htt i
    show (t i : Ω) ∈ _
    rw [hj]; exact h2 j
  · rw [Fin.append_right]; exact h3 i

theorem existsChartAdjoinGaussUnits_of_valuation_algebraMap_eq_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsChartAdjoinGaussUnits k Ω w := by
  classical
  intro K C N a ha hG0
  have hG : IsGaussTuple w K a := ⟨fun i h => by have := ha i; rw [h] at this; simp at this, fun P d => by
    simp only [ha, one_pow, Finset.prod_const_one, mul_one]; exact hG0 P d⟩
  have hE : Set.range a ∪ ((∅ : Finset Ω) : Set Ω) = Set.range a := by simp
  set R' := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a)) with hR'
  have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have haR : ∀ i, a i ∈ R' := fun i =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hR1 : ∀ f ∈ R', w f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) (by
    rintro _ ⟨i, rfl⟩; exact (ha i).le))
  have hm1 : ∀ β, w (laurentMonomial a β) = 1 := fun β => by simp [valuation_laurentMonomial, ha]
  have hle : K ≤ K ⊔ adjoin k (Set.range a) := le_sup_left
  obtain ⟨C', h1, h2, ⟨hs, hW⟩, h4⟩ := exists_chart_extension_of_isGaussTuple (K' := K ⊔ adjoin k (Set.range a)) hw C a hG ha ∅ C.x C.y R'
    (by rw [hE]) (by rw [hE]) (by simp) (fun i => ⟨hCR (C.x_mem i).1, (C.x_mem i).2⟩)
    (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩) (by simp) (fun i => MemIdealSpan.apply (z := Sum.elim C.x C.y) i) C.valIndep
    (eq_rationalRank_restrict (fun i => hle (C.mem_of_mem_centerRing (C.x_mem i).1)) C.valIndep fun f hf h0 => by
      obtain ⟨h, hh, hh0, β, e⟩ := exists_valuation_eq_mul_laurentMonomial_of_isGaussTuple hG rfl hf h0
      rw [e, map_mul, hm1, mul_one]; exact monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C h hh hh0)
    (residueIntegral_sup_adjoin_of_isGaussTuple hG rfl hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) fun h hh β hβ => by
      rw [map_mul, hm1, mul_one] at hβ
      obtain ⟨G, hG1, hG2, hG3⟩ := C.res_int h hh hβ.le
      exact IsResidueIntegral.mul hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) ⟨hβ.le, G, hG1, fun i => hCR (hG2 i), hG3⟩
        (IsResidueIntegral.of_mem hR1 (prod_mem fun i _ => zpow_mem_of_inv_mem (haR i) (inv_mem_centerSubalgebra (haR i) (ha i)) _)))
    (isPBasisIn_sup_adjoin_of_isGaussTuple C hG rfl _ (by
        rintro (i | j | l)
        · exact hle (C.mem_of_mem_centerRing (C.x_mem i).1)
        · exact hle (C.mem_of_mem_centerRing (C.y_mem j).1)
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
          · simpa using hle (C.mem_of_mem_centerRing (C.W_mem i))
          · simpa using (le_sup_right : adjoin k (Set.range a) ≤ K ⊔ _) (subset_adjoin k _ ⟨i, rfl⟩))
      (by simp [ValuationChart.CoordinateIndex, add_assoc]) fun F hF => ⟨by
        rintro (i | j | l)
        · exact hF (.inl i)
        · exact hF (.inr (.inl j))
        · show C.W l ∈ F
          simpa using hF (.inr (.inr (Fin.castAdd N l))), fun i => by simpa using hF (.inr (.inr (Fin.natAdd C.s i)))⟩)
  refine ⟨C', h1, h2, h4, (finCongr hs).trans finSumFinEquiv.symm, fun l => ?_⟩
  rw [hW l, Equiv.trans_apply, finCongr_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast hs l) <;> simp

theorem rationalRank_eq_and_residueIntegral_of_optionFrame_basis {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (hG : IsGaussVariable w K a) (hSp : MonomialValuesSpan w K C.x)
    {r' cP : ℕ} (b : Module.Basis (Fin r' ⊕ Fin cP) ℤ (Option (Fin C.r) → ℤ)) (u : Option (Fin C.r) → Ω) (hu : u = optionFrame C a)
    (hVI : Desingularization.MultiplicativelyIndependentValues w (fun j : Fin r' => laurentMonomial u (b (.inl j)))) (heq1 : ∀ l, w (laurentMonomial u (b (.inr l))) = 1)
    (hzero : ∀ a, w (laurentMonomial u a) = 1 → ∀ j, b.repr a (.inl j) = 0)
    (hmon : ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a))
    (hx'K : ∀ j, laurentMonomial u (b (.inl j)) ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) :
    r' = Desingularization.rationalRank (Desingularization.restrict w (K ⊔ k⟮a⟯)) ∧
    (∀ R' : Subalgebra k Ω, C.R ≤ R' → (∀ f ∈ R', w f ≤ 1) → (∀ f ∈ R', w f = 1 → f⁻¹ ∈ R') →
      (∀ l, laurentMonomial u (b (.inr l)) ∈ R') → ResidueIntegral w (K ⊔ k⟮a⟯) R') ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t' : ι → Ω), (∀ j, t' j ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) →
      Fintype.card ι = C.r + C.c + C.s + 1 → (∀ F : Subfield Ω, (∀ j, t' j ∈ F) →
        (∀ q', laurentMonomial u (b q') ∈ F) ∧ (∀ j, C.y j ∈ F) ∧ ∀ l, C.W l ∈ F) → IsPBasisIn (ringExpChar Ω) (K ⊔ k⟮a⟯) t' := by
  classical
  have hK1 : (K ⊔ k⟮a⟯ : IntermediateField k Ω) = K ⊔ adjoin k (Set.range fun _ : Fin 1 => a) := by simp
  have hGT := isGaussTuple_fin_one_of_isGaussVariable hG
  have hux : ∀ (α : Fin C.r → ℤ) (β : Fin 1 → ℤ), laurentMonomial u (fun o => Option.elim o (β 0) α) =
      laurentMonomial C.x α * laurentMonomial (fun _ : Fin 1 => a) β := fun α β => by
    simp [laurentMonomial, Fintype.prod_option, hu, optionFrame, mul_comm]
  have hwx : ∀ α, w (laurentMonomial u α) = w (laurentMonomial (fun j => laurentMonomial u (b (.inl j))) fun j => b.repr α (.inl j)) := fun α => by
    rw [hmon α, valuation_laurentMonomial, valuation_laurentMonomial, Fintype.prod_sum_type]
    simp only [heq1, one_zpow, Finset.prod_const_one, mul_one]
  have hrk : r' = Desingularization.rationalRank (Desingularization.restrict w (K ⊔ k⟮a⟯)) := by
    refine eq_rationalRank_restrict hx'K hVI fun f hf h0 => ?_
    obtain ⟨h, hh, hh0, β, e⟩ := exists_valuation_eq_mul_laurentMonomial_of_isGaussTuple hGT hK1 hf h0
    obtain ⟨n, hn, α, hα⟩ := hSp h hh hh0
    refine ⟨n, hn, _, Eq.trans ?_ (hwx fun o => Option.elim o (((n : ℤ) • β) 0) α)⟩
    rw [hux, e, map_mul, map_mul, mul_pow, hα, laurentMonomial_zsmul, map_zpow₀, zpow_natCast]
  have hResidueIntegral : ∀ R' : Subalgebra k Ω, C.R ≤ R' → (∀ f ∈ R', w f ≤ 1) → (∀ f ∈ R', w f = 1 → f⁻¹ ∈ R') →
      (∀ l, laurentMonomial u (b (.inr l)) ∈ R') → ResidueIntegral w (K ⊔ k⟮a⟯) R' := by
    intro R' hCR h1 hi hζ
    refine residueIntegral_sup_adjoin_of_isGaussTuple hGT hK1 h1 hi fun h hh β hβ => ?_
    have hh0 : h ≠ 0 := by rintro rfl; simp at hβ
    obtain ⟨n, hn, α, hα⟩ := hSp h hh hh0
    have hm0 := laurentMonomial_ne_zero C.monomialCoords_ne_zero α
    have hw1 : w (h ^ n / laurentMonomial C.x α) = 1 := by
      rw [map_div₀, map_pow, hα, div_self ((Valuation.ne_zero_iff w).2 hm0)]
    set γ : Option (Fin C.r) → ℤ := fun o => Option.elim o (((n : ℤ) • β) 0) α with hγ
    have e : (h * laurentMonomial (fun _ : Fin 1 => a) β) ^ n = h ^ n / laurentMonomial C.x α * laurentMonomial u γ := by
      rw [hγ, hux, laurentMonomial_zsmul, zpow_natCast, mul_pow]; field_simp
    have hγ1 : w (laurentMonomial u γ) = 1 := by
      have := congrArg w e
      rw [map_pow, hβ, one_pow, map_mul, hw1, one_mul] at this
      exact this.symm
    refine IsResidueIntegral.of_pow h1 hi hn ?_
    rw [e]
    refine IsResidueIntegral.mul h1 hi ?_ (IsResidueIntegral.of_mem h1 ?_)
    · obtain ⟨G, hG1, hG2, hG3⟩ := C.res_int _ (K.div_mem (pow_mem hh n)
        (laurentMonomial_mem K (fun i => C.mem_of_mem_centerRing (C.x_mem i).1) α)) hw1.le
      exact ⟨hw1.le, G, hG1, fun i => hCR (hG2 i), hG3⟩
    · rw [hmon γ, show laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr γ) = ∏ i, laurentMonomial u (b i) ^ b.repr γ i from rfl,
        Fintype.prod_sum_type]
      refine mul_mem (prod_mem fun j _ => by rw [hzero γ hγ1 j, zpow_zero]; exact one_mem _)
        (prod_mem fun l _ => zpow_mem_of_inv_mem (hζ l) (hi _ (hζ l) (heq1 l)) _)
  have hPB : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t' : ι → Ω), (∀ j, t' j ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) →
      Fintype.card ι = C.r + C.c + C.s + 1 → (∀ F : Subfield Ω, (∀ j, t' j ∈ F) →
        (∀ q', laurentMonomial u (b q') ∈ F) ∧ (∀ j, C.y j ∈ F) ∧ ∀ l, C.W l ∈ F) →
        IsPBasisIn (ringExpChar Ω) (K ⊔ k⟮a⟯) t' := by
    intro ι _ _ t' ht' hc hF
    refine isPBasisIn_sup_adjoin_of_isGaussTuple C hGT hK1 t' ht' (by simp [hc, ValuationChart.CoordinateIndex, add_assoc]) fun F hF' => ?_
    obtain ⟨h1, h2, h3⟩ := hF F hF'
    have hm : ∀ o, u o ∈ F := fun o => by
      have := hmon (Pi.single o 1)
      rw [laurentMonomial_single] at this
      rw [this]; exact prod_mem fun j _ => zpow_mem (h1 j) _
    exact ⟨by rintro (i | j | l); exacts [by have := hm (some i); rwa [hu] at this, h2 j, h3 l],
      fun _ => by have := hm none; rwa [hu] at this⟩
  exact ⟨hrk, hResidueIntegral, hPB⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
