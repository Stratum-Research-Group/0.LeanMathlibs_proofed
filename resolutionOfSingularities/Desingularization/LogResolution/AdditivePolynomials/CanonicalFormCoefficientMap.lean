import Desingularization.LogResolution.AdditivePolynomials.MaximalPositionRankCurve
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem isCurveOfLevelDegree_map_mapRingHom {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    {γ : Matrix (Fin m) (Fin m) (Polynomial κ)} (hγ : IsCurveOfLevelDegree S (RingHom.id κ) γ) {E : Type u} [Field E]
    (T : κ →+* E) : IsCurveOfLevelDegree S T (γ.map (Polynomial.mapRingHom T)) := by
  refine ⟨?_, ?_, isLevelAtLeast_map _ hγ.2.2.1, ?_⟩
  · have := memUnitriangularStabilizer_map _ (Polynomial.mapRingHom T) J γ hγ.1
    have heq : (Polynomial.mapRingHom T).comp (Polynomial.C.comp (RingHom.id κ)) =
        Polynomial.C.comp T := RingHom.ext fun x => by simp
    rwa [heq] at this
  · ext a l
    have h := congrFun (congrFun hγ.2.1 a) l
    simp only [Matrix.map_apply] at h ⊢
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, h]
    by_cases hal : a = l
    · subst hal; simp
    · simp [Matrix.one_apply_ne hal]
  · intro a l h
    exact Polynomial.natDegree_map_le.trans (hγ.2.2.2 a l h)

theorem map_coeff_map_mapRingHom {κ E : Type u} [Field κ] [Field E] (T : κ →+* E)
    (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (k : ℕ) :
    (γ.map (Polynomial.mapRingHom T)).map (fun f => f.coeff k) = γ.map (fun f => T (f.coeff k)) := by
  ext a l; simp [Polynomial.coeff_map]

theorem map_coeff_mul_eq_pow_smul_mul_of_linearSubst {p : ℕ} [Fact p.Prime] (hS : SeparableSpecialization.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : TotalDegreeBounded J) (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (a₀ l₀ : Fin m)
    (hγ : IsCurveOfLevelDegree S (RingHom.id κ) γ) (h1 : (γ a₀ l₀).coeff 1 = 1)
    (hz : ∀ a l, positionRank a l < positionRank a₀ l₀ → (γ a l).coeff 1 = 0)
    (hmax : ∀ c, IsCurveOfLevelDegree S (RingHom.id κ) c → ∀ a l, (c a l).coeff 1 ≠ 0 →
      (∀ a' l', positionRank a' l' < positionRank a l → (c a' l').coeff 1 = 0) → positionRank a l ≤ positionRank a₀ l₀)
    {E : Type u} [Field E] (T₁ T₂ : κ →+* E) (hT₁ : IsSeparableHom p T₁)
    (A : Matrix (Fin m) (Fin m) E) (hA : IsLowerTriangular A) (hdiag : ∀ a, A a a ≠ 0)
    (hAJ : ∀ G ∈ spanMap T₂ J, linearSubst A G ∈ spanMap T₁ J) (i : ℕ) :
    γ.map (fun f => T₂ (f.coeff i)) * A =
      (A l₀ l₀ / A a₀ a₀) ^ i • (A * γ.map fun f => T₁ (f.coeff i)) := by
  classical
  haveI : Infinite E := by
    haveI := infinite_of_isSepClosed p κ; exact Infinite.of_injective T₁ T₁.injective
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A (isLowerTriangular_of_forall_lt_eq_zero hA)]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hdiag a)
  letI := A.invertibleOfIsUnitDet hdet
  have hAi : ∀ a l, a < l → A⁻¹ a l = 0 := fun a l h =>
    (Matrix.blockTriangular_inv_of_blockTriangular (isLowerTriangular_of_forall_lt_eq_zero hA)) h
  have hAiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAii : ∀ a, A⁻¹ a a = (A a a)⁻¹ := fun a => by
    have := mul_apply_self_of_lowerTriangular hAi hA a; rw [hAiA, Matrix.one_apply_eq] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have hP : ∀ a l, a < l → ((A⁻¹).map Polynomial.C) a l = 0 := fun a l h => by simp [hAi a l h]
  have hQ : ∀ a l, a < l → (A.map Polynomial.C) a l = 0 := fun a l h => by simp [hA a l h]
  have hPQ : (A⁻¹).map Polynomial.C * A.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hAiA, Matrix.map_one _ (map_zero _) (map_one _)]
  have h₁ := isCurveOfLevelDegree_map_mapRingHom S hγ T₁
  have h₂ := isCurveOfLevelDegree_map_mapRingHom S hγ T₂
  have hcl := isLevelAtLeast_conj_of_isLowerTriangular S.hr hP hQ hPQ h₂.1.1 h₂.2.2.1
  have hPext : ∀ H ∈ spanMap (Polynomial.C.comp T₁) J,
      linearSubst ((A⁻¹).map Polynomial.C) H ∈ spanMap (Polynomial.C.comp T₂) J := by
    apply linearSubst_mem_spanMap_of_forall_mem; intro G hG
    rw [← map_map, ← map_linearSubst]
    exact map_mem_spanMap T₂ Polynomial.C J _ (linearSubst_inv_mem_spanMap_of_linearSubst_mem EB T₁ T₂ A hdet hAJ _ (Submodule.subset_span ⟨G, hG, rfl⟩))
  have hQext : ∀ H ∈ spanMap (Polynomial.C.comp T₂) J,
      linearSubst (A.map Polynomial.C) H ∈ spanMap (Polynomial.C.comp T₁) J := by
    apply linearSubst_mem_spanMap_of_forall_mem; intro G hG
    rw [← map_map, ← map_linearSubst]
    exact map_mem_spanMap T₁ Polynomial.C J _ (hAJ _ (Submodule.subset_span ⟨G, hG, rfl⟩))
  obtain ⟨c', hc'def⟩ : ∃ c', c' = (A⁻¹).map Polynomial.C * γ.map (Polynomial.mapRingHom T₂) *
      A.map Polynomial.C := ⟨_, rfl⟩
  rw [← hc'def] at hcl
  have hst : MemUnitriangularStabilizer (Polynomial.C.comp T₁) J c' :=
    ⟨hcl.1, fun H hH => by
      rw [hc'def, linearSubst_mul, linearSubst_mul, AlgHom.comp_apply, AlgHom.comp_apply]
      exact hQext _ (h₂.1.2 _ (hPext _ hH))⟩
  have h0' : c'.map (fun f => f.coeff 0) = 1 := by
    rw [hc'def, map_coeff_map_C_mul_mul_map_C, h₂.2.1, Matrix.mul_one, hAiA]
  have hc' : IsCurveOfLevelDegree S T₁ c' := ⟨hst, h0', hcl.2.1, fun a l h => by
    rw [hcl.2.2 a l h]
    show (Polynomial.C (A⁻¹ a a) * (γ.map (Polynomial.mapRingHom T₂)) a l *
      Polynomial.C (A l l)).natDegree ≤ S.d
    exact (Polynomial.natDegree_mul_C_le _ _).trans ((Polynomial.natDegree_C_mul_le _ _).trans
      (h₂.2.2.2 a l h))⟩
  obtain ⟨t, htdef⟩ : ∃ t, t = A l₀ l₀ / A a₀ a₀ := ⟨_, rfl⟩
  obtain ⟨γt, hγtdef⟩ : ∃ g, g = (γ.map (Polynomial.mapRingHom T₁)).map (rescaleX t) := ⟨_, rfl⟩
  have hγt : IsCurveOfLevelDegree S T₁ γt := by rw [hγtdef]; exact isCurveOfLevelDegree_map_rescaleX S T₁ h₁ t
  have hγti := isCurveOfLevelDegree_inv S EB T₁ hγt
  obtain ⟨δ, hδdef⟩ : ∃ g, g = c' * γt⁻¹ := ⟨_, rfl⟩
  have hδ : IsCurveOfLevelDegree S T₁ δ := by rw [hδdef]; exact isCurveOfLevelDegree_mul S T₁ hc' hγti
  have hδ1 : δ.map (fun f => f.coeff 1) =
      A⁻¹ * γ.map (fun f => T₂ (f.coeff 1)) * A + -(t • γ.map (fun f => T₁ (f.coeff 1))) := by
    rw [hδdef, map_coeff_one_mul_of_coeff_zero_eq_one hc'.2.1 hγti.2.1, map_coeff_one_inv_eq_neg hγt.1.1 hγt.2.1, hc'def, map_coeff_map_C_mul_mul_map_C, hγtdef,
      map_coeff_map_rescaleX, map_coeff_map_mapRingHom, map_coeff_map_mapRingHom, pow_one]
  have hM₂ : ∀ a l, positionRank a l < positionRank a₀ l₀ → (γ.map (fun f => T₂ (f.coeff 1))) a l = 0 := by
    intro a l h; simp [hz a l h]
  have hr := lowerTriangular_mul_mul_apply_of_positionRank hAi hA hM₂
  have hzero : ∀ a l, positionRank a l ≤ positionRank a₀ l₀ → (δ.map (fun f => f.coeff 1)) a l = 0 := by
    intro a l h; rw [hδ1]
    rcases lt_or_eq_of_le h with h | h
    · rw [Matrix.add_apply, hr.1 a l h, Matrix.neg_apply, Matrix.smul_apply]; simp [hz a l h]
    · obtain ⟨rfl, rfl⟩ := eq_and_eq_of_positionRank_eq h
      rw [Matrix.add_apply, hr.2 _ _ rfl, Matrix.neg_apply, Matrix.smul_apply]
      simp only [Matrix.map_apply, h1, map_one, mul_one, hAii, htdef, smul_eq_mul]
      rw [div_eq_inv_mul]; ring
  have hδ1eq : δ = 1 := by
    by_contra hne
    have hX : δ.map (fun f => f.coeff 1) ≠ 0 := fun h => hne (eq_one_of_map_coeff_one_eq_zero S EB T₁ hT₁ hδ h)
    obtain ⟨a, l, hnz, hmin⟩ := exists_ne_zero_forall_positionRank_lt_eq_zero hX
    have hgt : positionRank a₀ l₀ < positionRank a l := by
      by_contra h; exact hnz (hzero a l (by omega))
    obtain ⟨δ₀, hst₀, h00, hnz₀, hz₀, hlev₀, hdeg₀⟩ := exists_memUnitriangularStabilizer_C_preserving_level hS hJ T₁ hT₁ δ hδ.1 hδ.2.1 a l 1 hnz
    have hδ₀ : IsCurveOfLevelDegree S (RingHom.id κ) δ₀ :=
      ⟨by rwa [RingHom.comp_id], h00, hlev₀ _ hδ.2.2.1, hdeg₀ _ _ hδ.2.2.2⟩
    have := hmax δ₀ hδ₀ a l hnz₀ (fun a' l' h => hz₀ a' l' 1 (hmin a' l' h))
    omega
  have hc'eq : c' = γt := by
    calc c' = δ * γt := by rw [hδdef, mul_assoc, inv_mul_eq_one_of_isLowerUnitriangular hγt.1.1, mul_one]
      _ = γt := by rw [hδ1eq, one_mul]
  have key := congrArg (fun M => M.map (fun f => f.coeff i)) hc'eq
  rw [hc'def, map_coeff_map_C_mul_mul_map_C, hγtdef, map_coeff_map_rescaleX, map_coeff_map_mapRingHom, map_coeff_map_mapRingHom] at key
  rw [← htdef]
  calc γ.map (fun f => T₂ (f.coeff i)) * A =
      A * (A⁻¹ * γ.map (fun f => T₂ (f.coeff i)) * A) := by
        rw [← mul_assoc, ← mul_assoc, hAAi, Matrix.one_mul]
    _ = _ := by rw [key, Matrix.mul_smul]

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
