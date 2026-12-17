import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.GaussNormBound
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AbhyankarValueGroup
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AbhyankarResidueField
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries (AbhyankarValueGroupFinite AbhyankarResidueAlgebraic)

theorem exists_intermediateField_isAlgebraic_adjoin {W : Type u} [Field W] (F₁ : Subfield W) (t : Finset W) :
    ∃ (M : IntermediateField F₁ W) (t' : Finset M),
      (∀ x : W, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set W)) x → x ∈ M) ∧
      ∀ x : M, IsAlgebraic (IntermediateField.adjoin F₁ (t' : Set M)) x := by
  classical
  set K := IntermediateField.adjoin F₁ (t : Set W) with hK
  set M : IntermediateField F₁ W := (algebraicClosure K W).restrictScalars F₁ with hM
  have hmem : ∀ x : W, x ∈ M ↔ IsAlgebraic K x := fun x => by
    rw [hM, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  have htM : ∀ x ∈ t, x ∈ M := fun x hx =>
    (hmem x).2 (isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin F₁ _ hx⟩ : K))
  refine ⟨M, t.subtype (· ∈ M), fun x hx => (hmem x).2 hx, fun x => ?_⟩
  set K' := IntermediateField.adjoin F₁ ((t.subtype (· ∈ M) : Finset M) : Set M) with hK'
  have himg : (M.val '' ((t.subtype (· ∈ M) : Finset M) : Set M)) = (t : Set W) := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact (Finset.mem_subtype.1 hz)
    · intro hy; exact ⟨⟨y, htM y hy⟩, Finset.mem_subtype.2 hy, rfl⟩
  have hmap : K'.map M.val = K := by rw [hK', IntermediateField.adjoin_map, himg]
  have hin : ∀ z : K', ((algebraMap M W).comp (algebraMap K' M)) z ∈ K := fun z => by
    rw [← hmap]; exact (IntermediateField.mem_map K').2 ⟨z, z.2, rfl⟩
  let f : K' →+* K := RingHom.codRestrict ((algebraMap M W).comp (algebraMap K' M)) K hin
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ K'.map M.val := hmap ▸ hy
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map K').1 hy'
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  have hx : IsAlgebraic K ((algebraMap M W) x) := (hmem x).1 x.2
  exact hx.of_ringHom_of_comp_eq f (algebraMap M W) hf (algebraMap M W).injective (RingHom.ext fun _ => rfl)

section
variable {κ : Type u} [Field κ]

noncomputable def leadingCoeffMonoidWithZeroHom (h01 : ZeroAndOneEqSingle.{u}) (hm : NormCoefficientProperties.LeadingCoeffMul.{u}) (hne : NormCoefficientProperties.CoeffOrdNeZero.{u}) : RealHahnSeriesField κ →*₀ κ where
  toFun := leadingCoeff
  map_zero' := zero_coeff h01 _
  map_one' := by
    have h : leadingCoeff (1 : RealHahnSeriesField κ) = leadingCoeff (1 : RealHahnSeriesField κ) * leadingCoeff (1 : RealHahnSeriesField κ) := by
      simpa using hm κ 1 1
    have h0 : leadingCoeff (1 : RealHahnSeriesField κ) ≠ 0 := hne κ 1 one_ne_zero
    exact mul_left_cancel₀ h0 (by rw [mul_one, ← h])
  map_mul' := hm κ

theorem order_eq_zero_of_norm_eq_one (x : RealHahnSeriesField κ) (hx : ‖x‖ = 1) : x.order = 0 := by
  rw [RealHahnSeriesField.norm_def] at hx
  split_ifs at hx with h
  · exact absurd hx zero_ne_one
  · have := Real.exp_eq_one_iff _ |>.1 hx
    linarith

end

theorem leadingCoeffsAlgebraicOverFiniteAdjoin_of_abhyankar (hV : AbhyankarValueGroupFinite.{u}) (hR : AbhyankarResidueAlgebraic.{u}) (hU : IsUltrametric.{u}) (hRes : CoeffZeroIsResidueHom.{u}) (h01 : ZeroAndOneEqSingle.{u})
    (hm : NormCoefficientProperties.LeadingCoeffMul.{u}) (hne : NormCoefficientProperties.CoeffOrdNeZero.{u}) : LeadingCoeffsAlgebraicOverFiniteAdjoin.{u} := by
  intro κ _ _ k₁ G F₁ L hF₁ _ _ hFL ⟨t, ht⟩
  classical
  have := hU κ
  obtain ⟨M, t', hM, hMalg⟩ := exists_intermediateField_isAlgebraic_adjoin F₁ t
  let w : Valuation M ℝ≥0 := (NormedField.valuation (K := RealHahnSeriesField κ)).comap (algebraMap M (RealHahnSeriesField κ))
  have hw : ∀ x : M, w x = ‖(x : RealHahnSeriesField κ)‖₊ := fun x => rfl
  obtain ⟨E, hE0, hE⟩ := hV F₁ M w t' hMalg
  obtain ⟨T, hT1, hT⟩ := hR F₁ M w t' hMalg
  obtain ⟨hr1, hr2, hr3, -⟩ := hRes κ
  have hint : ∀ x : w.integer, ‖((x : M) : RealHahnSeriesField κ)‖ ≤ 1 := fun x => by
    have h : ‖((x : M) : RealHahnSeriesField κ)‖₊ ≤ 1 := x.2
    exact_mod_cast h
  let res : w.integer →+* κ :=
    { toFun := fun x => ((x : M) : RealHahnSeriesField κ).coeff 0
      map_one' := hr3
      map_mul' := fun x y => (hr1 _ _ (hint x) (hint y)).2
      map_zero' := zero_coeff h01 0
      map_add' := fun x y => (hr1 _ _ (hint x) (hint y)).1 }
  set t'' : Finset κ := E.image (fun ε => leadingCoeff ((ε : M) : RealHahnSeriesField κ)) ∪ T.image (fun τ => ((τ : M) : RealHahnSeriesField κ).coeff 0) with ht''
  set K₂ := IntermediateField.adjoin k₁ (t'' : Set κ) with hK₂
  let B : Subring M := ((K₂.toSubfield.toSubring).comap res).map w.integer.subtype
  have hk₁ : ∀ a ∈ k₁, a ∈ K₂ := fun a ha => K₂.algebraMap_mem (⟨a, ha⟩ : k₁)
  have hB : Subring.closure ({x : M | (∃ γ : F₁, algebraMap F₁ M γ = x) ∧ w x ≤ 1} ∪ (T : Set M)) ≤ B := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨⟨γ, rfl⟩, hx⟩ | hx)
    · exact Subring.mem_map.2 ⟨⟨_, hx⟩, hk₁ _ (hF₁ _ γ.2 0).1, rfl⟩
    · refine Subring.mem_map.2 ⟨⟨x, hT1 x hx⟩, ?_, rfl⟩
      exact IntermediateField.subset_adjoin k₁ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have hresalg : ∀ u : M, w u ≤ 1 → IsAlgebraic K₂ ((u : RealHahnSeriesField κ).coeff 0) := by
    intro u hu
    obtain ⟨Q, hQc, ⟨i, hi⟩, hQu⟩ := hT u hu
    have hQO : (↑Q.coeffs : Set M) ⊆ w.integer := by
      intro c hc
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
      obtain ⟨c', -, hc'⟩ := Subring.mem_map.1 (hB (hQc n))
      rw [← hc']; exact c'.2
    have hQ' : (Q.toSubring w.integer hQO).map w.integer.subtype = Q := Polynomial.map_toSubring _ _ _
    have hcf : ∀ n, (((Q.toSubring w.integer hQO).coeff n : w.integer) : M) = Q.coeff n := fun n =>
      Polynomial.coeff_toSubring _ _ _
    have hcoef : ∀ n, ((Q.toSubring w.integer hQO).map res).coeff n ∈ K₂ := by
      intro n
      obtain ⟨c', hc1, hc'⟩ := Subring.mem_map.1 (hB (hQc n))
      have : (Q.toSubring w.integer hQO).coeff n = c' := Subtype.ext (by rw [hcf]; exact hc'.symm)
      rw [Polynomial.coeff_map, this]; exact hc1
    have hne0 : (Q.toSubring w.integer hQO).map res ≠ 0 := by
      intro h
      have h1 : res ((Q.toSubring w.integer hQO).coeff i) = 0 := by
        rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
      have h2 : ‖((((Q.toSubring w.integer hQO).coeff i : w.integer) : M) : RealHahnSeriesField κ)‖ < 1 := (hr2 _ (hint _)).1 h1
      rw [hcf] at h2
      have h3 : ‖((Q.coeff i : M) : RealHahnSeriesField κ)‖₊ = 1 := hi
      have h4 : ‖((Q.coeff i : M) : RealHahnSeriesField κ)‖ = 1 := by rw [← coe_nnnorm, h3, NNReal.coe_one]
      linarith
    have hev : ((Q.toSubring w.integer hQO).map res).eval (res ⟨u, hu⟩) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      refine (hr2 _ (hint _)).2 ?_
      have h5 : ((((Q.toSubring w.integer hQO).eval ⟨u, hu⟩ : w.integer)) : M) = Q.eval u := by
        conv_rhs => rw [← hQ', Polynomial.eval_map]
        exact (Polynomial.eval₂_at_apply w.integer.subtype (⟨u, hu⟩ : w.integer)).symm
      rw [h5]
      have h6 : ‖((Q.eval u : M) : RealHahnSeriesField κ)‖₊ < 1 := hQu
      exact_mod_cast h6
    have hl : (Q.toSubring w.integer hQO).map res ∈ Polynomial.lifts (algebraMap K₂ κ) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoef n⟩, rfl⟩
    obtain ⟨R, hRR⟩ := (Polynomial.mem_lifts _).1 hl
    exact ⟨R, fun h => hne0 (by rw [← hRR, h, Polynomial.map_zero]),
      by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hRR]; exact hev⟩
  have hκ : ∀ a : κ, a ∈ (algebraicClosure K₂ κ).toSubfield ↔ IsAlgebraic K₂ a := fun a =>
    (Iff.rfl : a ∈ (algebraicClosure K₂ κ).toSubfield ↔ a ∈ algebraicClosure K₂ κ).trans mem_algebraicClosure_iff
  have hK₂κ : ∀ a ∈ K₂, a ∈ (algebraicClosure K₂ κ).toSubfield := fun a ha =>
    (hκ a).2 (isAlgebraic_algebraMap (⟨a, ha⟩ : K₂))
  refine ⟨(algebraicClosure K₂ κ).toSubfield, t'', fun a ha => hK₂κ a (hk₁ a ha), ?_, ?_, fun a ha => (hκ a).1 ha⟩
  · exact (IsAlgClosure.isAlgClosed K₂ : IsAlgClosed (algebraicClosure K₂ κ))
  · intro f hf
    set lcH := leadingCoeffMonoidWithZeroHom (κ := κ) h01 hm hne with hlcH
    change lcH f ∈ _
    by_cases hf0 : f = 0
    · rw [hf0, map_zero]; exact Subfield.zero_mem _
    have hfM : f ∈ M := hM f (ht f hf)
    obtain ⟨N, γ, n, u, hN, hu, hfe⟩ := hE ⟨f, hfM⟩ (fun h => hf0 (congrArg Subtype.val h))
    have h1 : f ^ N = ((γ : RealHahnSeriesField κ)) * (∏ ε ∈ E, ((ε : M) : RealHahnSeriesField κ) ^ n ε) * (u : RealHahnSeriesField κ) := by
      have := congrArg M.val hfe
      rw [map_pow, map_mul, map_mul, map_prod] at this
      simp only [map_zpow₀] at this
      exact this
    have h2 := congrArg lcH h1
    rw [map_pow, map_mul, map_mul, map_prod] at h2
    simp only [map_zpow₀] at h2
    refine (hκ _).2 (IsAlgebraic.of_pow hN ((hκ _).1 ?_))
    rw [h2]
    refine mul_mem (mul_mem (hK₂κ _ (hk₁ _ (hF₁ _ γ.2 _).1)) (prod_mem fun ε hε => zpow_mem (hK₂κ _ ?_) _)) ?_
    · exact IntermediateField.subset_adjoin k₁ _
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hε)))
    · have h7 : ‖(u : RealHahnSeriesField κ)‖₊ = 1 := hu
      have h8 : ‖(u : RealHahnSeriesField κ)‖ = 1 := by rw [← coe_nnnorm, h7, NNReal.coe_one]
      have h9 : lcH (u : RealHahnSeriesField κ) = (u : RealHahnSeriesField κ).coeff 0 := by
        change (u : RealHahnSeriesField κ).coeff (u : RealHahnSeriesField κ).order = _
        rw [order_eq_zero_of_norm_eq_one _ h8]
      rw [h9]
      exact (hκ _).2 (hresalg u hu.le)

theorem leadingCoeffsAlgebraicOverFiniteAdjoin : LeadingCoeffsAlgebraicOverFiniteAdjoin.{u} :=
  leadingCoeffsAlgebraicOverFiniteAdjoin_of_abhyankar TeichmullerExpansion.TeichmullerSeries.abhyankarValueGroupFinite TeichmullerExpansion.TeichmullerSeries.abhyankarResidueAlgebraic isUltrametric coeffZeroIsResidueHom zeroAndOneEqSingle NormCoefficientProperties.leadingCoeffMul NormCoefficientProperties.coeffOrdNeZero

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
