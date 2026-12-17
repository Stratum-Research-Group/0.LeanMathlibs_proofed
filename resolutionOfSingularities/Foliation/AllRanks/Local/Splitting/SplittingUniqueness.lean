import Foliation.AllRanks.Local.Splitting.SplittingExistence

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem span_rows_mul_of_isUnit_det {d q : ℕ} (Y : Matrix (Fin d) (Fin d) Ω) (hY : IsUnit Y.det)
    (g : Matrix (Fin d) (Fin q) Ω) : Submodule.span Ω (Set.range (Y * g)) = Submodule.span Ω (Set.range g) := by
  have hrow : ∀ (Y' : Matrix (Fin d) (Fin d) Ω) (g' : Matrix (Fin d) (Fin q) Ω) b, (Y' * g') b = Y' b ᵥ* g' := fun Y' g' b => by
    ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; rw [hrow]; exact vecMul_mem_span_rows g _
  · rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩
    have e : g b = Y⁻¹ b ᵥ* (Y * g) := by
      rw [← hrow Y⁻¹ (Y * g) b, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hY, Matrix.one_mul]
    rw [e]; exact vecMul_mem_span_rows _ _

theorem eq_zero_of_twistedSylvesterOp_eq_zero {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {D : Derivation k Ω Ω} {s : ℝ}
    (hlev : IsAdmissibleLevel F D s) {d₁ d₂ : ℕ} (A₁ : Matrix (Fin d₁) (Fin d₁) Ω) (A₂ : Matrix (Fin d₂) (Fin d₂) Ω)
    (h1 : IsIntegralMatrix A₁) (h2 : IsIntegralMatrix A₂) (hSy : ResidualSylvesterInjective A₁ A₂) (C : Matrix (Fin d₂) (Fin d₁) Ω)
    (hLL : F.valuePow (-s) • entrywiseDeriv D C + C * A₁ - A₂ * C = 0) : C = 0 := by
  by_contra hne
  obtain ⟨a, b, hab⟩ : ∃ a b, C a b ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hne (Matrix.ext hcon)
  have hc : (C a b)⁻¹ ≠ 0 := inv_ne_zero hab
  have := ((twistedSylvesterOp_isometry K F hStd D s hlev d₁ d₂ A₁ A₂ h1 h2 hSy C _ hc).2).1
    (by rw [hLL, smul_zero]; intro i j; simp)
  have h := this a b
  rw [Matrix.smul_apply, smul_eq_mul, inv_mul_cancel₀ hab, norm_one] at h
  exact lt_irrefl _ h

theorem residueSplitting_unique {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h6 : LatticeInterSubspaceSummand Ω)
    {D : Derivation k Ω Ω} {s : ℝ} (hlev : IsAdmissibleLevel F D s) {n : ℕ} (B P : Matrix (Fin n) (Fin n) Ω)
    (hP : IsUnit P.det) (hInt : IsIntegralMatrix (F.valuePow (-s) • Statement.gaugeTransform D B P)) (P₁ P₂ : Polynomial Ω) (hip1 : IsIntegralPoly P₁)
    (hip2 : IsIntegralPoly P₂) (hcop : IsCoprimeResidue P₁ P₂) (M₁ M₂ M₁' M₂' : Submodule Ω (Fin n → Ω))
    (h : IsResidueSplitting F D B P s P₁ P₂ M₁ M₂) (h' : IsResidueSplitting F D B P s P₁ P₂ M₁' M₂') : M₁' = M₁ ∧ M₂' = M₂ := by
  classical
  obtain ⟨hcompl, hs1, hs2, hlat, hres⟩ := h
  obtain ⟨hcompl', hs1', hs2', -, hres'⟩ := h'
  obtain ⟨E₁, hLB1, -, -⟩ := h6 inferInstance n P hP M₁
  obtain ⟨E₂, hLB2, -, -⟩ := h6 inferInstance n P hP M₂
  have hd : Module.finrank Ω M₁ + Module.finrank Ω M₂ = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
  have hd' : Module.finrank Ω M₁' + Module.finrank Ω M₂' = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl', Module.finrank_fin_fun]
  obtain ⟨Rinv, hRR, hRR'⟩ := exists_inv_adapted_rows hcompl.1 E₁ E₂ hLB1.1 hLB2.1 hLB1.2.1 hLB2.2.1 hd
  have hRlat : ∀ i, MemRowLattice P (Matrix.fromRows E₁ E₂ i) := by
    rintro (a | b)
    · exact hLB1.2.2.1 a
    · exact hLB2.2.2.1 b
  have hPR : ∀ kk, IsIntegralVector (P kk ᵥ* Rinv) := by
    intro kk
    have hin : MemRowLattice P (P kk) := by
      have e : P kk ᵥ* P⁻¹ = (P * P⁻¹) kk := by ext; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
      intro j
      rw [e, Matrix.mul_nonsing_inv P hP, Matrix.one_apply]; split_ifs <;> simp
    obtain ⟨w₁, hw₁, w₂, hw₂, hl1, hl2, hsum⟩ := hlat _ hin
    obtain ⟨c₁, hc₁, rfl⟩ := hLB1.2.2.2 w₁ hw₁ hl1
    obtain ⟨c₂, hc₂, rfl⟩ := hLB2.2.2.2 w₂ hw₂ hl2
    have e : P kk = Sum.elim c₁ c₂ ᵥ* Matrix.fromRows E₁ E₂ := by
      rw [vecMul_fromRows]; exact hsum
    rw [e, Matrix.vecMul_vecMul, hRR', Matrix.vecMul_one]
    rintro (a | b)
    · exact hc₁ a
    · exact hc₂ b
  have hPRi : IsIntegralMatrix (P * Rinv) := fun kk i => by
    have := hPR kk i; simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct] using this
  obtain ⟨hX12, hX21⟩ := offDiagBlocks_zero_of_stable D B hcompl.1 E₁ E₂ hLB1.1 hLB2.1 hLB1.2.1 hLB2.2.1 Rinv hRR hs1 hs2
  have hres1 := (hres M₁ P₁ (Or.inl ⟨rfl, rfl⟩)).1
  have hres2 := (hres M₂ P₂ (Or.inr ⟨rfl, rfl⟩)).1
  obtain ⟨hARi, hSy12, hSy21⟩ := isIntegralMatrix_sylv_adaptedBasis hStd hlev B P hP hInt (Matrix.fromRows E₁ E₂) Rinv hRR hRR'
    hRlat hPR hX12 hX21 P₁ P₂ hip1 hip2 hcop (fun a => hres1 _ (hLB1.1 a) (hLB1.2.2.1 a))
    (fun b => hres2 _ (hLB2.1 b) (hLB2.2.2.1 b))
  set R := Matrix.fromRows E₁ E₂ with hRdef
  set GR := gaugeTransform D B R Rinv with hGR
  have hx : F.valuePow (-s) ≠ 0 := hStd.2.valuePow_ne_zero (-s) (Submodule.neg_mem _ hlev.2.1)

  have happ : ∀ (Mi : Submodule Ω (Fin n → Ω)) (Pi : Polynomial Ω) (Mi' : Submodule Ω (Fin n → Ω)),
      (∀ w ∈ Mi, MemRowLattice P w → IsInMaximalIdealVector ((w ᵥ* P⁻¹) ᵥ* aeval (F.valuePow (-s) • Statement.gaugeTransform D B P) Pi)) →
      (∀ c : Fin n → Ω, IsIntegralVector c → IsInMaximalIdealVector (c ᵥ* aeval (F.valuePow (-s) • Statement.gaugeTransform D B P) Pi) →
        ∃ w ∈ Mi', MemRowLattice P w ∧ IsInMaximalIdealVector (w ᵥ* P⁻¹ - c)) →
      ∀ i, R i ∈ Mi → ∃ w ∈ Mi', MemRowLattice P w ∧ IsInMaximalIdealVector (w ᵥ* Rinv - (1 : Matrix _ _ Ω) i) := by
    intro Mi Pi Mi' ha hb i hi
    obtain ⟨w, hw, hwl, hws⟩ := hb _ (hRlat i) (ha _ hi (hRlat i))
    refine ⟨w, hw, hwl, ?_⟩
    have e1 : R i ᵥ* Rinv = (1 : Matrix _ _ Ω) i := by
      rw [← hRR']; ext j; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
    have e2 : w ᵥ* Rinv - (1 : Matrix _ _ Ω) i = (w ᵥ* P⁻¹ - R i ᵥ* P⁻¹) ᵥ* (P * Rinv) := by
      rw [← e1, Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
    rw [e2]; exact isInMaximalIdealVector_vecMul_isIntegralMatrix hws hPRi
  choose h hhM hhL hhS using fun a => happ M₁ P₁ M₁' hres1 (hres' M₁' P₁ (Or.inl ⟨rfl, rfl⟩)).2 (Sum.inl a) (hLB1.1 a)
  choose g hgM hgL hgS using fun b => happ M₂ P₂ M₂' hres2 (hres' M₂' P₂ (Or.inr ⟨rfl, rfl⟩)).2 (Sum.inr b) (hLB2.1 b)
  set hm : Matrix (Fin (Module.finrank Ω M₁)) (Fin n) Ω := Matrix.of h with hhm
  set gm : Matrix (Fin (Module.finrank Ω M₂)) (Fin n) Ω := Matrix.of g with hgm

  set Γ₂ := gm * Rinv with hΓ₂
  set Y₂ : Matrix (Fin (Module.finrank Ω M₂)) (Fin (Module.finrank Ω M₂)) Ω := Γ₂.toCols₂ with hY₂
  set X₂ : Matrix (Fin (Module.finrank Ω M₂)) (Fin (Module.finrank Ω M₁)) Ω := Γ₂.toCols₁ with hX₂
  have hΓrow₂ : ∀ b, Γ₂ b = g b ᵥ* Rinv := fun b => by
    ext j; simp [hΓ₂, hgm, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hY₂s : IsSmallMatrix (Y₂ - 1) := fun b b' => by
    have := hgS b (Sum.inr b')
    rw [Pi.sub_apply, ← hΓrow₂] at this
    simpa [hY₂, Matrix.toCols₂, Matrix.one_apply] using this
  have hX₂s : IsSmallMatrix X₂ := fun b a => by
    have := hgS b (Sum.inl a)
    rw [Pi.sub_apply, ← hΓrow₂] at this
    simpa [hX₂, Matrix.toCols₁, Matrix.one_apply] using this
  have hY₂i : IsIntegralMatrix Y₂ := by have := isIntegralMatrix_add isIntegralMatrix_one (isIntegralMatrix_of_isSmallMatrix hY₂s); rwa [add_sub_cancel] at this
  obtain ⟨hY₂u, hY₂inv⟩ := isUnit_det_and_isIntegralMatrix_inv_of_isSmallMatrix_sub_one hY₂i hY₂s
  have hgR : gm = Γ₂ * R := by rw [hΓ₂, Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hΓ₂c : Γ₂ = Matrix.fromCols X₂ Y₂ := by ext b j; rcases j with j | j <;> rfl
  have hYg₂ : Y₂⁻¹ * gm = lowerGraphRows (Y₂⁻¹ * X₂) * R := by
    rw [hgR, ← Matrix.mul_assoc, hΓ₂c, Matrix.mul_fromCols, Matrix.nonsing_inv_mul _ hY₂u]; rfl
  have hgind : LinearIndependent Ω gm := by
    show LinearIndependent Ω (fun b => gm b)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c ᵥ* gm = 0 := by rw [Matrix.vecMul_eq_sum]; exact hc
    have h1 : c ᵥ* Y₂ = 0 := by
      ext b'
      have := congrFun (congrArg (· ᵥ* Rinv) h0) (Sum.inr b')
      simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
      rw [← hΓ₂] at this
      simpa [hY₂, Matrix.toCols₂, Matrix.vecMul, dotProduct] using this
    have := congrArg (· ᵥ* Y₂⁻¹) h1
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hY₂u, Matrix.vecMul_one, Matrix.zero_vecMul] at this
    exact fun b => congrFun this b

  set Γ₁ := hm * Rinv with hΓ₁
  set Y₁ : Matrix (Fin (Module.finrank Ω M₁)) (Fin (Module.finrank Ω M₁)) Ω := Γ₁.toCols₁ with hY₁
  set X₁ : Matrix (Fin (Module.finrank Ω M₁)) (Fin (Module.finrank Ω M₂)) Ω := Γ₁.toCols₂ with hX₁
  have hΓrow₁ : ∀ a, Γ₁ a = h a ᵥ* Rinv := fun a => by
    ext j; simp [hΓ₁, hhm, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hY₁s : IsSmallMatrix (Y₁ - 1) := fun a a' => by
    have := hhS a (Sum.inl a')
    rw [Pi.sub_apply, ← hΓrow₁] at this
    simpa [hY₁, Matrix.toCols₁, Matrix.one_apply] using this
  have hX₁s : IsSmallMatrix X₁ := fun a b => by
    have := hhS a (Sum.inr b)
    rw [Pi.sub_apply, ← hΓrow₁] at this
    simpa [hX₁, Matrix.toCols₂, Matrix.one_apply] using this
  have hY₁i : IsIntegralMatrix Y₁ := by have := isIntegralMatrix_add isIntegralMatrix_one (isIntegralMatrix_of_isSmallMatrix hY₁s); rwa [add_sub_cancel] at this
  obtain ⟨hY₁u, hY₁inv⟩ := isUnit_det_and_isIntegralMatrix_inv_of_isSmallMatrix_sub_one hY₁i hY₁s
  have hhR : hm = Γ₁ * R := by rw [hΓ₁, Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hΓ₁c : Γ₁ = Matrix.fromCols Y₁ X₁ := by ext a j; rcases j with j | j <;> rfl
  have hYh₁ : Y₁⁻¹ * hm = upperGraphRows (Y₁⁻¹ * X₁) * R := by
    rw [hhR, ← Matrix.mul_assoc, hΓ₁c, Matrix.mul_fromCols, Matrix.nonsing_inv_mul _ hY₁u]; rfl
  have hhind : LinearIndependent Ω hm := by
    show LinearIndependent Ω (fun a => hm a)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c ᵥ* hm = 0 := by rw [Matrix.vecMul_eq_sum]; exact hc
    have h1 : c ᵥ* Y₁ = 0 := by
      ext a'
      have := congrFun (congrArg (· ᵥ* Rinv) h0) (Sum.inl a')
      simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
      rw [← hΓ₁] at this
      simpa [hY₁, Matrix.toCols₁, Matrix.vecMul, dotProduct] using this
    have := congrArg (· ᵥ* Y₁⁻¹) h1
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hY₁u, Matrix.vecMul_one, Matrix.zero_vecMul] at this
    exact fun a => congrFun this a

  have hle₂ : Submodule.span Ω (Set.range gm) ≤ M₂' := by
    rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact hgM b
  have hle₁ : Submodule.span Ω (Set.range hm) ≤ M₁' := by
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact hhM a
  have hf₂ := Submodule.finrank_mono hle₂
  have hf₁ := Submodule.finrank_mono hle₁
  rw [finrank_span_eq_card hgind, Fintype.card_fin] at hf₂
  rw [finrank_span_eq_card hhind, Fintype.card_fin] at hf₁
  have hM₂' : Submodule.span Ω (Set.range gm) = M₂' :=
    Submodule.eq_of_le_of_finrank_eq hle₂ (by rw [finrank_span_eq_card hgind, Fintype.card_fin]; omega)
  have hM₁' : Submodule.span Ω (Set.range hm) = M₁' :=
    Submodule.eq_of_le_of_finrank_eq hle₁ (by rw [finrank_span_eq_card hhind, Fintype.card_fin]; omega)
  have hM₂'' : M₂' = Submodule.span Ω (Set.range (lowerGraphRows (Y₂⁻¹ * X₂) * R)) := by
    rw [← hYg₂, span_rows_mul_of_isUnit_det _ (Matrix.isUnit_nonsing_inv_det Y₂ hY₂u), hM₂']
  have hM₁'' : M₁' = Submodule.span Ω (Set.range (upperGraphRows (Y₁⁻¹ * X₁) * R)) := by
    rw [← hYh₁, span_rows_mul_of_isUnit_det _ (Matrix.isUnit_nonsing_inv_det Y₁ hY₁u), hM₁']

  have hC₂ : Y₂⁻¹ * X₂ = 0 := by
    have hst := hs2'
    rw [hM₂''] at hst
    have heq := (riccati_iff_lowerGraphRows_stable D GR _).1 ((span_rows_stable_iff_exists D B R Rinv hRR hRR' _).1 hst)
    rw [hX12, hX21, neg_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add] at heq
    refine eq_zero_of_twistedSylvesterOp_eq_zero hStd hlev (F.valuePow (-s) • GR.toBlocks₁₁) (F.valuePow (-s) • GR.toBlocks₂₂)
      (fun a b => hARi _ _) (fun a b => hARi _ _) hSy12 _ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_sub, heq, smul_zero]
  have hC₁ : Y₁⁻¹ * X₁ = 0 := by
    have hst := hs1'
    rw [hM₁''] at hst
    have heq := (riccati_iff_upperGraphRows_stable D GR _).1 ((span_rows_stable_iff_exists D B R Rinv hRR hRR' _).1 hst)
    rw [hX12, hX21, neg_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add] at heq
    refine eq_zero_of_twistedSylvesterOp_eq_zero hStd hlev (F.valuePow (-s) • GR.toBlocks₂₂) (F.valuePow (-s) • GR.toBlocks₁₁)
      (fun a b => hARi _ _) (fun a b => hARi _ _) hSy21 _ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_sub, heq, smul_zero]
  constructor
  · rw [hM₁'', hC₁, upperGraphRows_mul, Matrix.zero_mul, add_zero, span_eq_of_isLatticeInterBasis hLB1]
  · rw [hM₂'', hC₂, lowerGraphRows_mul, Matrix.zero_mul, zero_add, span_eq_of_isLatticeInterBasis hLB2]

end Foliation.AllRanks.Local.Splitting
