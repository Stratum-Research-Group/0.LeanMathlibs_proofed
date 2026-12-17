import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TranslationSwap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem moveCommutesWithBall_of_coeffSpanProperties (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : MoveCommutesWithBall vk := by
  intro K _ _ σ σ' ι _ _ R₀ R τ q x ε v T hτ hq hR₀ hsep htr hqv hTR hT0 hqR hx hv hTs
  classical
  obtain ⟨uT, huTR, huT1, hτT⟩ := hTs
  obtain ⟨hUTiR, hUT⟩ := hA.coefIn_inv (hasCoeffsIn_rename_inlEmbedding (σ' := σ') huTR)
    (by rw [constantCoeff_rename, huT1]; exact isUnitIn_one R)
  have hgex : ∀ i, ∃ gi : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) gi ∧ killCompl (inrEmbedding σ σ') gi = X i ∧
      killCompl (inlEmbedding σ σ') gi = 0 ∧
      mapCoeffsSumSwap q.toRingHom (τ (x i)) = (if ε i then rename (inlEmbedding σ σ') (τ (x i)) * (1 + rename (inlEmbedding σ σ') (τ T) * gi)
        else rename (inlEmbedding σ σ') (τ (x i)) + rename (inlEmbedding σ σ') (τ T) * gi) := by
    intro i
    have hxi := hx i
    have hqi := htr i
    cases hε : ε i
    · simp only [hε, Bool.false_eq_true, if_false] at hxi hqi ⊢
      obtain ⟨gi, h1, h2, h3, h4⟩ := exists_mapCoeffsSumSwap_eq_of_additive_translation q.toRingHom hq hT0 hqR i hxi
        (by rw [hτ (x i)]; exact hqi) huT1 hUTiR hUT
      exact ⟨gi, h1, h2, h3, by rw [h4, hτT]⟩
    · simp only [hε, if_true] at hxi hqi ⊢
      obtain ⟨u, hu, hu1, hτx⟩ := hxi
      obtain ⟨gi, h1, h2, h3, h4⟩ := exists_mapCoeffsSumSwap_eq_of_multiplicative_translation hR₀ hA q.toRingHom hq hT0 hTR hqR i (x i) hqi hu hu1 huT1 hUTiR hUT
      exact ⟨gi, h1, h2, h3, by rw [hτx, h4, hτT]⟩
  choose g hgR hgkR hgkL hgeq using hgex
  have hc0 : ∀ s, constantCoeff ((Sum.elim (fun i => X (Sum.inl i)) g : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K) s) = 0 := by
    rintro (s | i)
    · simp
    · show constantCoeff (g i) = 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact coeff_eq_zero_of_killCompl_inlEmbedding_eq_zero (hgkL i) 0 (by rw [splitExponent_zero]; rfl)
  have hc := hasSubst_of_constantCoeff_zero hc0
  obtain ⟨τ1, h1⟩ := hA.exists_powerSeriesHom_compose q τ
  obtain ⟨τ2, h2⟩ := hA.exists_powerSeriesHom_compose τ q
  let Lh : K →ₐ[k] MvPowerSeries (σ ⊕ σ') K := ((rename (Equiv.sumComm σ' σ)).restrictScalars k).comp τ1
  let Rh : K →ₐ[k] MvPowerSeries (σ ⊕ σ') K := ((substAlgHom hc).restrictScalars k).comp τ2
  have hLh : ∀ f, Lh f = mapCoeffsSumSwap q.toRingHom (τ f) := fun f => by
    show rename (Equiv.sumComm σ' σ) (τ1 f) = _
    rw [h1]; rfl
  have hRh : ∀ f, Rh f = substAlgHom hc (mapCoeffsSum τ.toRingHom (q f)) := fun f => by
    show substAlgHom hc (τ2 f) = _
    rw [h2]; rfl
  have hSL : ∀ A : MvPowerSeries σ K, substAlgHom hc (rename (inlEmbedding σ σ') A) = rename (inlEmbedding σ σ') A := by
    intro A
    rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
    congr 1
    funext s
    simp [subst_X hc]
  have hSX : ∀ i, substAlgHom hc (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = g i := fun i => by
    rw [substAlgHom_apply, subst_X hc]; rfl
  have hqk : ∀ c : k, q.toRingHom (algebraMap k K c) = C (algebraMap k K c) := fun c => by
    show q (algebraMap k K c) = _
    rw [q.commutes, MvPowerSeries.algebraMap_apply]
  have heq : Lh = Rh := by
    refine hB.uniq (Sum.elim x v) Lh Rh hsep ?_ ?_
    · intro f
      rw [hLh, hRh, substAlgHom_apply, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall.constantCoeff_subst _ hc hc0, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply, coeff_mapCoeffsSumSwap, coeff_mapCoeffsSum]
      simp only [splitExponent_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      exact ((congrArg (fun y => constantCoeff (q y)) (hτ f)).trans (hq f)).trans
        ((congrArg (fun y => constantCoeff (τ y)) (hq f)).trans (hτ f)).symm
    · rintro (i | b)
      · simp only [Sum.elim_inl]
        rw [hLh, hRh, hgeq i, htr i]
        cases hε : ε i
        · simp only [Bool.false_eq_true, if_false, map_add, map_mul, mapCoeffsSum_C, mapCoeffsSum_X, hSL, hSX]
          rfl
        · simp only [if_true, map_add, map_mul, map_one, mapCoeffsSum_C, mapCoeffsSum_X, hSL, hSX]
          rfl
      · simp only [Sum.elim_inr]
        obtain ⟨w, hw, _, hτv⟩ := hv b
        rw [hLh, hRh, hqv b, mapCoeffsSum_C, hSL, show τ.toRingHom (v b) = C (v b) * w from hτv, hτv,
          map_mul (mapCoeffsSumSwap q.toRingHom), mapCoeffsSumSwap_C, mapCoeffsSumSwap_eq_rename_of_hasCoeffsIn_bot q.toRingHom hqk hw,
          show q.toRingHom (v b) = C (v b) from hqv b, map_mul (rename (inlEmbedding σ σ')), rename_C, rename_C]
  have hA1 : ∀ i, HasCoeffsIn (R : Set K) (g i) ∧ ∀ d : (σ ⊕ σ') →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i)) :=
    fun i => ⟨hgR i, fun d hd => coeff_eq_of_killCompl_inrEmbedding_eq (W' := X (Sum.inr i)) (by rw [hgkR i, killCompl_inrEmbedding_X_inr]) d hd⟩
  have hA2 : ∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0 :=
    fun i d hd => coeff_eq_zero_of_killCompl_inlEmbedding_eq_zero (hgkL i) d hd
  have hA3 : ∀ f, (fun d => composeExpansions (⇑q) (⇑τ) f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (composeExpansions (⇑τ) (⇑q) f) := by
    intro f
    have e1 : mapCoeffsSumSwap q.toRingHom (τ f) = subst (Sum.elim (fun i => X (Sum.inl i)) g) (composeExpansions τ q f) := by
      rw [← hLh, heq, hRh, substAlgHom_apply]; rfl
    refine Eq.trans (?_ : _ = mapCoeffsSumSwap q.toRingHom (τ f)) e1
    ext d
    show coeff (splitExponent (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).1
        (q (coeff (splitExponent (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).2 (τ f))) = coeff d (mapCoeffsSumSwap q.toRingHom (τ f))
    rw [coeff_mapCoeffsSumSwap, splitExponent_equivMapDomain_sumComm]; rfl
  refine ⟨⟨g, hA1, hA2, hA3⟩, fun K₀ hτK hqK hxK hx0 hTK => ⟨g, fun i => ⟨?_, hA1 i⟩, hA2, hA3⟩⟩
  intro d
  have P_mul : ∀ {F G : MvPowerSeries (σ ⊕ σ') K}, (∀ d, coeff d F ∈ K₀) → (∀ d, coeff d G ∈ K₀) →
      ∀ d, coeff d (F * G) ∈ K₀ := fun hF hG d => by
    rw [coeff_mul]; exact K₀.sum_mem fun p _ => K₀.mul_mem (hF _) (hG _)
  have P_sub : ∀ {F G : MvPowerSeries (σ ⊕ σ') K}, (∀ d, coeff d F ∈ K₀) → (∀ d, coeff d G ∈ K₀) →
      ∀ d, coeff d (F - G) ∈ K₀ := fun hF hG d => by
    rw [map_sub]; exact K₀.sub_mem (hF _) (hG _)
  have P_one : ∀ d, coeff d (1 : MvPowerSeries (σ ⊕ σ') K) ∈ K₀ := fun d => by
    rw [coeff_one]; split_ifs
    · exact K₀.one_mem
    · exact K₀.zero_mem
  have P_ren : ∀ {A : MvPowerSeries σ K}, (∀ d, coeff d A ∈ K₀) → ∀ d, coeff d (rename (inlEmbedding σ σ') A) ∈ K₀ :=
    fun hA d => by
      rw [coeff_rename_inlEmbedding]; split_ifs
      · exact hA _
      · exact K₀.zero_mem
  have P_qq : ∀ {A : MvPowerSeries σ K}, (∀ d, coeff d A ∈ K₀) → ∀ d, coeff d (mapCoeffsSumSwap q.toRingHom A) ∈ K₀ :=
    fun hA d => by rw [coeff_mapCoeffsSumSwap]; exact hqK _ (hA _) _
  have hτxK := hτK (x i) (hxK i)
  have hτTK := hτK T hTK
  have hcT : constantCoeff (rename (inlEmbedding σ σ') (τ T)) ≠ 0 := by rw [constantCoeff_rename, hτ T]; exact hT0
  have hgi := hgeq i
  cases hε : ε i
  · simp only [hε, Bool.false_eq_true, if_false] at hgi
    have e : g i = (rename (inlEmbedding σ σ') (τ T))⁻¹ * (mapCoeffsSumSwap q.toRingHom (τ (x i)) - rename (inlEmbedding σ σ') (τ (x i))) := by
      rw [hgi, add_sub_cancel_left, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hcT, one_mul]
    rw [e]; exact P_mul (coeff_inv_mem K₀ (P_ren hτTK)) (P_sub (P_qq hτxK) (P_ren hτxK)) d
  · simp only [hε, if_true] at hgi
    have hcx : constantCoeff (rename (inlEmbedding σ σ') (τ (x i))) ≠ 0 := by
      rw [constantCoeff_rename, hτ (x i)]; exact hx0 i hε
    have e : g i = (rename (inlEmbedding σ σ') (τ T))⁻¹ *
        ((rename (inlEmbedding σ σ') (τ (x i)))⁻¹ * mapCoeffsSumSwap q.toRingHom (τ (x i)) - 1) := by
      rw [hgi, ← mul_assoc (rename (inlEmbedding σ σ') (τ (x i)))⁻¹, MvPowerSeries.inv_mul_cancel _ hcx, one_mul,
        add_sub_cancel_left, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hcT, one_mul]
    rw [e]
    exact P_mul (coeff_inv_mem K₀ (P_ren hτTK)) (P_sub (P_mul (coeff_inv_mem K₀ (P_ren hτxK)) (P_qq hτxK)) P_one) d

theorem coeff_mem_subfield_of_isTranslationBy {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ'] (τ : PowerSeriesHom vk K σ) (q : PowerSeriesHom vk K σ') (x : σ' → K)
    (ε : σ' → Bool) (T : K) (hτ : IsDeformationMap τ) (htr : IsTranslationBy q x ε X T) (hT0 : T ≠ 0) (hx0 : ∀ i, ε i = true → x i ≠ 0)
    (K₀ : Subfield K) (hτK : ∀ f ∈ K₀, ∀ d, coeff d (τ f) ∈ K₀) (hqK : ∀ f ∈ K₀, ∀ d, coeff d (q f) ∈ K₀)
    (hxK : ∀ i, x i ∈ K₀) (hTK : T ∈ K₀) (g : σ' → MvPowerSeries (σ ⊕ σ') K)
    (hg0 : ∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0)
    (hg : ∀ f, (fun d => composeExpansions (⇑q) (⇑τ) f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (composeExpansions (⇑τ) (⇑q) f)) :
    ∀ i d, coeff d (g i) ∈ K₀ := by
  classical
  have hc0 : ∀ s, constantCoeff ((Sum.elim (fun i => X (Sum.inl i)) g : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K) s) = 0 := by
    rintro (s | i)
    · simp
    · show constantCoeff (g i) = 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hg0 i 0 (by show (splitExponent (0 : (σ ⊕ σ') →₀ ℕ)).2 = 0; rw [splitExponent_zero]; rfl)
  have hc := hasSubst_of_constantCoeff_zero hc0
  have hSL : ∀ A : MvPowerSeries σ K, substAlgHom hc (rename (inlEmbedding σ σ') A) = rename (inlEmbedding σ σ') A := by
    intro A
    rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
    congr 1
    funext s
    simp [subst_X hc]
  have hSX : ∀ i, substAlgHom hc (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = g i := fun i => by
    rw [substAlgHom_apply, subst_X hc]; rfl
  have hid : ∀ f, mapCoeffsSumSwap q.toRingHom (τ f) = substAlgHom hc (mapCoeffsSum τ.toRingHom (q f)) := by
    intro f
    have e1 : (fun d => composeExpansions (⇑q) (⇑τ) f (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)) = mapCoeffsSumSwap q.toRingHom (τ f) := by
      ext d
      show coeff (splitExponent (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).1
          (q (coeff (splitExponent (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).2 (τ f))) = coeff d (mapCoeffsSumSwap q.toRingHom (τ f))
      rw [coeff_mapCoeffsSumSwap, splitExponent_equivMapDomain_sumComm]; rfl
    rw [← e1, hg f, substAlgHom_apply]; rfl
  intro i d
  have P_mul : ∀ {F G : MvPowerSeries (σ ⊕ σ') K}, (∀ d, coeff d F ∈ K₀) → (∀ d, coeff d G ∈ K₀) →
      ∀ d, coeff d (F * G) ∈ K₀ := fun hF hG d => by
    rw [coeff_mul]; exact K₀.sum_mem fun p _ => K₀.mul_mem (hF _) (hG _)
  have P_sub : ∀ {F G : MvPowerSeries (σ ⊕ σ') K}, (∀ d, coeff d F ∈ K₀) → (∀ d, coeff d G ∈ K₀) →
      ∀ d, coeff d (F - G) ∈ K₀ := fun hF hG d => by
    rw [map_sub]; exact K₀.sub_mem (hF _) (hG _)
  have P_one : ∀ d, coeff d (1 : MvPowerSeries (σ ⊕ σ') K) ∈ K₀ := fun d => by
    rw [coeff_one]; split_ifs
    · exact K₀.one_mem
    · exact K₀.zero_mem
  have P_ren : ∀ {A : MvPowerSeries σ K}, (∀ d, coeff d A ∈ K₀) → ∀ d, coeff d (rename (inlEmbedding σ σ') A) ∈ K₀ :=
    fun hA d => by
      rw [coeff_rename_inlEmbedding]; split_ifs
      · exact hA _
      · exact K₀.zero_mem
  have P_qq : ∀ {A : MvPowerSeries σ K}, (∀ d, coeff d A ∈ K₀) → ∀ d, coeff d (mapCoeffsSumSwap q.toRingHom A) ∈ K₀ :=
    fun hA d => by rw [coeff_mapCoeffsSumSwap]; exact hqK _ (hA _) _
  have hτxK := hτK (x i) (hxK i)
  have hτTK := hτK T hTK
  have hcT : constantCoeff (rename (inlEmbedding σ σ') (τ T)) ≠ 0 := by rw [constantCoeff_rename, hτ T]; exact hT0
  have hgi := hid (x i)
  rw [htr i] at hgi
  cases hε : ε i
  · simp only [hε, Bool.false_eq_true, if_false, map_add, map_mul, mapCoeffsSum_C, mapCoeffsSum_X, hSL, hSX] at hgi
    have hgi' : mapCoeffsSumSwap q.toRingHom (τ (x i)) = rename (inlEmbedding σ σ') (τ (x i)) + rename (inlEmbedding σ σ') (τ T) * g i := hgi
    have e : g i = (rename (inlEmbedding σ σ') (τ T))⁻¹ * (mapCoeffsSumSwap q.toRingHom (τ (x i)) - rename (inlEmbedding σ σ') (τ (x i))) := by
      rw [hgi', add_sub_cancel_left, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hcT, one_mul]
    rw [e]; exact P_mul (coeff_inv_mem K₀ (P_ren hτTK)) (P_sub (P_qq hτxK) (P_ren hτxK)) d
  · simp only [hε, if_true, map_add, map_mul, map_one, mapCoeffsSum_C, mapCoeffsSum_X, hSL, hSX] at hgi
    have hgi' : mapCoeffsSumSwap q.toRingHom (τ (x i)) = rename (inlEmbedding σ σ') (τ (x i)) * (1 + rename (inlEmbedding σ σ') (τ T) * g i) := hgi
    have hcx : constantCoeff (rename (inlEmbedding σ σ') (τ (x i))) ≠ 0 := by
      rw [constantCoeff_rename, hτ (x i)]; exact hx0 i hε
    have e : g i = (rename (inlEmbedding σ σ') (τ T))⁻¹ *
        ((rename (inlEmbedding σ σ') (τ (x i)))⁻¹ * mapCoeffsSumSwap q.toRingHom (τ (x i)) - 1) := by
      rw [hgi', ← mul_assoc (rename (inlEmbedding σ σ') (τ (x i)))⁻¹, MvPowerSeries.inv_mul_cancel _ hcx, one_mul,
        add_sub_cancel_left, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hcT, one_mul]
    rw [e]
    exact P_mul (coeff_inv_mem K₀ (P_ren hτTK)) (P_sub (P_mul (coeff_inv_mem K₀ (P_ren hτxK)) (P_qq hτxK)) P_one) d

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
