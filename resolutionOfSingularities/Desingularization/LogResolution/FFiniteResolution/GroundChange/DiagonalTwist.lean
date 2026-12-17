import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.LogResolution.OrthonormalPBasis.WoundnessInvariance
open Finset MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.DiagonalLinearSubstitution

section
variable {m : ℕ} {R : Type u} [Field R]

noncomputable def prodPow (d : Fin m → R) (β : Fin m →₀ ℕ) : R := ∏ a, d a ^ β a

private lemma sum_C_diagonal_mul_X (d : Fin m → R) (a : Fin m) :
    (∑ l, C (Matrix.diagonal d a l) * X l : MvPolynomial (Fin m) R) = C (d a) * X a := by
  rw [Finset.sum_eq_single a]
  · simp [Matrix.diagonal_apply_eq]
  · intro l _ hl
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hl)]
  · simp

private lemma linearSubst_diagonal_monomial (d : Fin m → R) (β : Fin m →₀ ℕ) (c : R) :
    linearSubst (Matrix.diagonal d) (MvPolynomial.monomial β c) = MvPolynomial.monomial β (c * prodPow d β) := by
  rw [linearSubst, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [sum_C_diagonal_mul_X, mul_pow, Finset.prod_mul_distrib, ← C_pow]
  rw [← map_prod C, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), algebraMap_eq,
    prodPow, C_mul]
  ring

private lemma coeff_linearSubst_diagonal (d : Fin m → R) (f : MvPolynomial (Fin m) R) (γ : Fin m →₀ ℕ) :
    (linearSubst (Matrix.diagonal d) f).coeff γ = f.coeff γ * prodPow d γ := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  simp only [linearSubst_diagonal_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_mul]

theorem hasIntegralMonicTriangularBasis_map_linearSubst_diagonal {mo : MonomialOrder.{0, 0} (Fin m)} (O : Subring R) (d : Fin m → R)
    (hd : ∀ a, d a ∈ O)
    (hd' : ∀ a, (d a)⁻¹ ∈ O) (hd0 : ∀ a, d a ≠ 0) (V : Submodule R (MvPolynomial (Fin m) R))
    (h : HasIntegralMonicTriangularBasis mo O V) : HasIntegralMonicTriangularBasis mo O (V.map (linearSubst (Matrix.diagonal d)).toLinearMap) := by
  classical
  obtain ⟨r, G, hspan, hO, hmon, hinj⟩ := h
  have hw : ∀ β, prodPow d β ∈ O := fun β => O.prod_mem fun a _ => O.pow_mem (hd a) _
  have hw' : ∀ β, (prodPow d β)⁻¹ ∈ O := fun β => by
    rw [prodPow, ← Finset.prod_inv_distrib]
    exact O.prod_mem fun a _ => by rw [← inv_pow]; exact O.pow_mem (hd' a) _
  have hw0 : ∀ β, prodPow d β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hd0 a)
  let H : Fin r → MvPolynomial (Fin m) R := fun s =>
    (prodPow d (mo.degree (G s)))⁻¹ • linearSubst (Matrix.diagonal d) (G s)
  have hc : ∀ s γ, (H s).coeff γ = (prodPow d (mo.degree (G s)))⁻¹ * ((G s).coeff γ * prodPow d γ) :=
    fun s γ => by
      simp only [H]
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_linearSubst_diagonal, smul_eq_mul]
  have hsupp : ∀ s, (H s).support = (G s).support := fun s => by
    ext γ
    rw [mem_support_iff, mem_support_iff, hc]
    simp [hw0]
  have hdeg : ∀ s, mo.degree (H s) = mo.degree (G s) := fun s => by
    unfold MonomialOrder.degree
    rw [hsupp]
  refine ⟨r, H, ?_, ?_, ?_, ?_⟩
  · rw [← hspan, Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      have e : (linearSubst (Matrix.diagonal d)).toLinearMap (G s) = (prodPow d (mo.degree (G s))) • H s := by
        simp only [H, smul_smul, mul_inv_cancel₀ (hw0 _), one_smul]
        rfl
      rw [Function.comp_apply, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro s β
    rw [hc]
    exact O.mul_mem (hw' _) (O.mul_mem (hO s β) (hw β))
  · intro s
    have hm := hmon s
    unfold MonomialOrder.Monic MonomialOrder.leadingCoeff at hm ⊢
    rw [hdeg, hc, hm, one_mul, inv_mul_cancel₀ (hw0 _)]
  · intro s t hst
    apply hinj
    simp only at hst ⊢
    rwa [hdeg, hdeg] at hst

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.DiagonalLinearSubstitution

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.DiagonalLinearSubstitution

theorem unitriangularNormLeOneOfDiagonalTwist {p : ℕ} [Fact p.Prime] : UnitriangularNormLeOneOfDiagonalTwist.{u} p := by
  intro κ _ _ j m u J hu hJ hW E _ _ _hroots φ₁ φ₂ e b hφ hob τ Δ hτ hΔ0 hΔ1 hV
  let _ : Algebra κ E := φ₁.toAlgebra
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨hmo, hUT, hsub, hsubs, hext⟩ := (unipotentCoordinateTower_properties.{u} : UnipotentTowerIntegralBasisProperties.{u})
  have hIntegralCharVanishing : ExistsIntegralCharacterVanishingOnStabilizer.{u} := existsIntegralCharacterVanishingOnStabilizer
  have hCharSplitsAnisotropically : CharacterSplitsAnisotropically.{u} p := characterSplitsAnisotropically_of_prime
  obtain ⟨mo, hgood⟩ := hmo m
  have hφle : ∀ (ψ : κ →+* E) (hψ : ∀ x, x ≠ 0 → ‖ψ x‖ = 1) c, ‖ψ c‖ ≤ 1 := fun ψ hψ c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hψ c hc).le
  have hO : ∀ c, algebraMap κ E c ∈ unitBall E := hφle φ₁ (fun x hx => (hφ x hx).1)
  have claim : ∀ (n : ℕ) (T : UnipotentCoordinateTower κ m n), ∀ g ∈ T.points E,
      HasIntegralMonicTriangularBasis mo (unitBall E) ((spanMap (algebraMap κ E) J).map (linearSubst g).toLinearMap) →
      ∀ a l, g a l ∈ unitBall E := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T g hg hI
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨x, hx⟩ := hg
      change T.S.map (aeval x) = g at hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      rw [hx0, matrix_map_aeval_zero] at hx
      rw [← hx]
      intro a l
      by_cases hal : a = l
      · simp [Matrix.one_apply, hal, (unitBall E).one_mem]
      · simp [Matrix.one_apply, hal, (unitBall E).zero_mem]
    obtain ⟨c, hcC, hcne, -, hcI⟩ := hIntegralCharVanishing κ m n T J mo hgood hn hJ hW
    have hcg := hcI E (unitBall E) hO g hg hI
    obtain ⟨r, e', T', d, α, hr, hre, ha, hchar, hR⟩ := hCharSplitsAnisotropically κ m n T c hcC hcne
    obtain ⟨hIm, hval⟩ := hR E
    set y : Fin r → E := fun l => aeval (entries g) (T'.ξ (Fin.castAdd e' l)) with hydef
    have hy : ∀ l, y l ∈ unitBall E := by
      refine norm_le_one_of_norm_evalAdditivePolynomial_le_one hp1 d α (fun c => hO c) ?_ y ?_
      · exact anisotropicPrincipalPartNormBound κ j r u d α hu ha E φ₁ e b (fun x hx => (hφ x hx).1) hob
      · rw [← hval g hg]; exact hcg
    set xx : Fin (r + e') → E := Fin.append y 0 with hxxdef
    have hxx : ∀ i, xx i ∈ unitBall E := by
      intro i
      refine Fin.addCases (fun l => ?_) (fun k => ?_) i
      · rw [hxxdef, Fin.append_left]; exact hy l
      · rw [hxxdef, Fin.append_right]; exact (unitBall E).zero_mem
    set σ := T'.S.map (aeval xx) with hσdef
    have hσO : ∀ a l, σ a l ∈ unitBall E := fun a l => aeval_mem _ hO xx hxx _
    have hσT : σ ∈ T.points E := hIm ▸ ⟨xx, rfl⟩
    obtain ⟨x', hx', -⟩ := T'.inv E xx
    set σ₂ := T'.S.map (aeval x') with hσ₂def
    have hσ₂T : σ₂ ∈ T.points E := hIm ▸ ⟨x', rfl⟩
    have hσ₂adj : σ₂ = σ.adjugate := by
      calc σ₂ = (σ.adjugate * σ) * σ₂ := by
            rw [Matrix.adjugate_mul, det_eq_one_of_isLowerUnitriangular σ (isLowerUnitriangular_of_mem_points T E σ hσT), one_smul, one_mul]
        _ = σ.adjugate := by rw [mul_assoc, hx', mul_one]
    have hσ₂O : ∀ a l, σ₂ a l ∈ unitBall E := hσ₂adj ▸ adjugate_apply_mem _ σ hσO
    have hgT' : g ∈ T'.points E := hIm.symm ▸ hg
    obtain ⟨xg, hxg⟩ := hgT'
    change T'.S.map (aeval xg) = g at hxg
    obtain ⟨x'', hx'', -⟩ := T'.mul E xg x'
    have hg'T' : g * σ₂ ∈ T'.points E := ⟨x'', by
      show T'.S.map (aeval x'') = g * σ₂
      rw [← hx'', hxg]⟩
    have hξ : ∀ l, aeval (entries (g * σ₂)) (T'.ξ (Fin.castAdd e' l)) = 0 := by
      intro l
      have h1 := hchar l E g hg σ₂ hσ₂T
      have h2 := hchar l E σ hσT σ₂ hσ₂T
      rw [hx', aeval_entries_one_eq_zero_of_isCharacter T _ (hchar l) E] at h2
      have h3 : aeval (entries σ) (T'.ξ (Fin.castAdd e' l)) = y l := by
        rw [hσdef, aeval_entries_map_coord T' E xx, hxxdef, Fin.append_left]
      rw [h1]
      rw [h3] at h2
      exact h2.symm
    obtain ⟨T'', hT''⟩ := hsub κ m r e' T'
    have hg'T'' : g * σ₂ ∈ T''.points E := by
      rw [hT'' E]; exact ⟨hg'T', hξ⟩
    have hI' : HasIntegralMonicTriangularBasis mo (unitBall E) ((spanMap (algebraMap κ E) J).map (linearSubst (g * σ₂)).toLinearMap) := by
      rw [linearSubst_mul, AlgHom.comp_toLinearMap, Submodule.map_comp]
      exact hsubs m mo hgood E (unitBall E) _ σ₂ (isLowerUnitriangular_of_mem_points T E σ₂ hσ₂T) hσ₂O hI
    have hg'O := ih e' (by omega) T'' (g * σ₂) hg'T'' hI'
    have hge : g = (g * σ₂) * σ := by rw [mul_assoc, mul_eq_one_comm.mp hx', mul_one]
    rw [hge]
    exact mul_apply_mem _ _ _ hg'O hσO
  have hne : ∀ a, Δ a a ≠ 0 := fun a h => by
    have := hΔ1 a
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hΔinv : Δ⁻¹ = Matrix.diagonal (fun a => (Δ a a)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    ext a l
    rw [Matrix.diagonal_mul, Matrix.one_apply]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (hne a)
    · rw [hΔ0 a l h, mul_zero]
  obtain ⟨n, T, hT⟩ := hUT κ m
  have hτT : τ ∈ T.points E := by rw [hT E]; exact hτ
  have hI : HasIntegralMonicTriangularBasis mo (unitBall E) ((spanMap (algebraMap κ E) J).map (linearSubst τ).toLinearMap) := by
    change HasIntegralMonicTriangularBasis mo (unitBall E) ((spanMap φ₁ J).map (linearSubst τ).toLinearMap)
    rw [hV, hΔinv]
    refine hasIntegralMonicTriangularBasis_map_linearSubst_diagonal (unitBall E) _ (fun a => ?_) (fun a => ?_) (fun a => inv_ne_zero (hne a)) _
      (hext m mo κ E φ₂ (unitBall E) J hJ (hφle φ₂ (fun x hx => (hφ x hx).2)))
    · rw [mem_unitBall_iff, norm_inv, hΔ1]; norm_num
    · rw [mem_unitBall_iff, inv_inv, hΔ1]
  exact fun a l => claim n T τ hτT hI a l

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
