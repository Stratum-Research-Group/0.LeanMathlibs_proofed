import Desingularization.LogResolution.AdditivePolynomials.WeightEchelonBasisExistence
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {κ : Type u} [Field κ] {m : ℕ}

noncomputable def linearSubstOfMatrix (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) :
    MvPolynomial (Fin m) κ →ₐ[κ] Polynomial (MvPolynomial (Fin m) κ) :=
  aeval fun a => ∑ l, (γ a l).map (C : κ →+* MvPolynomial (Fin m) κ) * Polynomial.C (X l)

variable (γ : Matrix (Fin m) (Fin m) (Polynomial κ))

lemma linearSubstOfMatrix_C (c : κ) : linearSubstOfMatrix γ (C c) = Polynomial.C (C c) := by
  rw [linearSubstOfMatrix, aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

lemma linearSubstOfMatrix_X (a : Fin m) : linearSubstOfMatrix γ (X a) =
    ∑ l, (γ a l).map (C : κ →+* MvPolynomial (Fin m) κ) * Polynomial.C (X l) := by
  rw [linearSubstOfMatrix, aeval_X]

lemma linearSubstOfMatrix_X_coeff (a : Fin m) (n : ℕ) : (linearSubstOfMatrix γ (X a)).coeff n = ∑ l, C ((γ a l).coeff n) * X l := by
  rw [linearSubstOfMatrix_X, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]

lemma linearSubstOfMatrix_coeff_zero (h0 : γ.map (fun f => f.coeff 0) = 1) (Q : MvPolynomial (Fin m) κ) :
    (linearSubstOfMatrix γ Q).coeff 0 = Q := by
  have key : ((Polynomial.constantCoeff).comp (linearSubstOfMatrix γ).toRingHom : MvPolynomial (Fin m) κ →+* _) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [linearSubstOfMatrix_C]
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
        Polynomial.constantCoeff_apply]
      rw [linearSubstOfMatrix_X_coeff]
      have : ∀ l, (γ a l).coeff 0 = (1 : Matrix (Fin m) (Fin m) κ) a l := fun l => by
        rw [← h0]; rfl
      simp only [this, Matrix.one_apply]
      simp [ite_mul, Finset.sum_ite_eq]
  have := congrArg (fun f => f Q) key
  simpa [Polynomial.constantCoeff_apply] using this

end
section
variable {κ : Type u} [Field κ] {m : ℕ}

noncomputable def toPolynomialOverMvPolynomial : MvPolynomial (Fin m) (Polynomial κ) →+* Polynomial (MvPolynomial (Fin m) κ) :=
  eval₂Hom (Polynomial.mapRingHom (C : κ →+* MvPolynomial (Fin m) κ)) fun l => Polynomial.C (X l)

lemma toPolynomialOverMvPolynomial_map_C (Q : MvPolynomial (Fin m) κ) : toPolynomialOverMvPolynomial (map Polynomial.C Q) = Polynomial.C Q := by
  have key : (toPolynomialOverMvPolynomial.comp (map (Polynomial.C : κ →+* Polynomial κ)) : MvPolynomial (Fin m) κ →+* _) =
      Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toPolynomialOverMvPolynomial]
    · intro a; simp [toPolynomialOverMvPolynomial]
  exact congrArg (fun f => f Q) key

lemma toPolynomialOverMvPolynomial_linearSubst (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (Q : MvPolynomial (Fin m) κ) :
    toPolynomialOverMvPolynomial (linearSubst γ (map Polynomial.C Q)) = linearSubstOfMatrix γ Q := by
  have key : (toPolynomialOverMvPolynomial.comp ((linearSubst γ).toRingHom.comp (map (Polynomial.C : κ →+* Polynomial κ))) :
      MvPolynomial (Fin m) κ →+* _) = (linearSubstOfMatrix γ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show linearSubst γ (C (Polynomial.C c)) = C (Polynomial.C c) from (linearSubst γ).commutes _, linearSubstOfMatrix_C]
      simp [toPolynomialOverMvPolynomial]
    · intro a
      simp only [RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [linearSubst, aeval_X, linearSubstOfMatrix_X, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [toPolynomialOverMvPolynomial]
  exact congrArg (fun f => f Q) key

lemma toPolynomialOverMvPolynomial_coeff_mem_span (J : Set (MvPolynomial (Fin m) κ)) (G : MvPolynomial (Fin m) (Polynomial κ))
    (hG : G ∈ spanMap Polynomial.C J) (n : ℕ) : (toPolynomialOverMvPolynomial G).coeff n ∈ Submodule.span κ J := by
  induction hG using Submodule.span_induction generalizing n with
  | mem x hx =>
    obtain ⟨Q, hQ, rfl⟩ := hx
    rw [toPolynomialOverMvPolynomial_map_C, Polynomial.coeff_C]
    split_ifs
    · exact Submodule.subset_span hQ
    · exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Polynomial.coeff_add]; exact Submodule.add_mem _ (hx n) (hy n)
  | smul f x _ hx =>
    rw [smul_eq_C_mul, map_mul, Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ij _ => ?_
    have : (toPolynomialOverMvPolynomial (C f : MvPolynomial (Fin m) (Polynomial κ))).coeff ij.1 = C (f.coeff ij.1) := by
      simp [toPolynomialOverMvPolynomial]
    rw [this, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hx ij.2)

lemma linearSubstOfMatrix_coeff_mem_span (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (J : Set (MvPolynomial (Fin m) κ))
    (hγ : MemUnitriangularStabilizer Polynomial.C J γ) (Q : MvPolynomial (Fin m) κ) (hQ : Q ∈ J) (n : ℕ) :
    (linearSubstOfMatrix γ Q).coeff n ∈ Submodule.span κ J := by
  rw [← toPolynomialOverMvPolynomial_linearSubst]
  exact toPolynomialOverMvPolynomial_coeff_mem_span J _ (hγ.2 _ (Submodule.subset_span ⟨Q, hQ, rfl⟩)) n

lemma linearSubstOfMatrix_coeff_mem_ideal_span (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (J : Set (MvPolynomial (Fin m) κ))
    (hγ : MemUnitriangularStabilizer Polynomial.C J γ) (Q : MvPolynomial (Fin m) κ) (hQ : Q ∈ Ideal.span J) (n : ℕ) :
    (linearSubstOfMatrix γ Q).coeff n ∈ Ideal.span J := by
  induction hQ using Submodule.span_induction generalizing n with
  | mem x hx =>
    have h := linearSubstOfMatrix_coeff_mem_span γ J hγ x hx n
    refine Submodule.span_induction (fun y hy => Ideal.subset_span hy) (Ideal.zero_mem _)
      (fun _ _ _ _ => Ideal.add_mem _) (fun c y _ hy => ?_) h
    rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hy
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Polynomial.coeff_add]; exact Ideal.add_mem _ (hx n) (hy n)
  | smul f x _ hx =>
    rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
    exact Ideal.sum_mem _ fun ij _ => Ideal.mul_mem_left _ _ (hx ij.2)

end
section
variable {B : Type u} [CommRing B]

noncomputable def taylorShift : Polynomial B →+* Polynomial (Polynomial B) :=
  (Polynomial.taylorAlgHom (Polynomial.X : Polynomial B)).toRingHom.comp (Polynomial.mapRingHom Polynomial.C)

lemma taylorShift_coeff_coeff (f : Polynomial B) (k l : ℕ) :
    ((taylorShift f).coeff k).coeff l = ((l + k).choose k : B) * f.coeff (l + k) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg, mul_add]
  | monomial n c =>
    simp only [taylorShift, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.taylorAlgHom_apply]
    rw [Polynomial.taylor_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
      Polynomial.coeff_monomial_apply, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases h : n = l + k
    · subst h; simp [mul_comm]
    · rw [if_neg h]
      by_cases hk : k ≤ n
      · rw [if_neg (by omega)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
end
section
variable {κ : Type u} [Field κ] {m : ℕ}

lemma sum_coeff_mul_coeff_of_isOneParameterSubgroup {γ : Matrix (Fin m) (Fin m) (Polynomial κ)} (hγ : IsOneParameterSubgroup γ) (a b : Fin m) (k l : ℕ) :
    ∑ i, (γ a i).coeff k * (γ i b).coeff l = ((l + k).choose k : κ) * (γ a b).coeff (l + k) := by
  have h := congrFun (congrFun (hγ.2 k l) a) b
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [h, add_comm k l]

lemma coeff_linearSubstOfMatrix_X (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (a : Fin m) (n : ℕ) :
    (linearSubstOfMatrix γ (X a)).coeff n = ∑ l, C ((γ a l).coeff n) * X l := linearSubstOfMatrix_X_coeff γ a n

theorem linearSubstOfMatrix_coeff_comp_coeff {γ : Matrix (Fin m) (Fin m) (Polynomial κ)} (hγ : IsOneParameterSubgroup γ) (Q : MvPolynomial (Fin m) κ)
    (k l : ℕ) : (linearSubstOfMatrix γ ((linearSubstOfMatrix γ Q).coeff k)).coeff l =
      C ((l + k).choose k : κ) * (linearSubstOfMatrix γ Q).coeff (l + k) := by
  have key : ((Polynomial.mapRingHom (linearSubstOfMatrix γ).toRingHom).comp (linearSubstOfMatrix γ).toRingHom :
      MvPolynomial (Fin m) κ →+* Polynomial (Polynomial (MvPolynomial (Fin m) κ))) =
      taylorShift.comp (linearSubstOfMatrix γ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [linearSubstOfMatrix_C, taylorShift]
    · intro a
      apply Polynomial.ext
      intro k
      apply Polynomial.ext
      intro l
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      rw [taylorShift_coeff_coeff, coeff_linearSubstOfMatrix_X, coeff_linearSubstOfMatrix_X, map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
      simp only [map_mul, linearSubstOfMatrix_C, coeff_linearSubstOfMatrix_X, Polynomial.coeff_C_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show (∑ x, C ((γ a x).coeff k) * (C ((γ x b).coeff l) * X b)) =
          C (∑ x, (γ a x).coeff k * (γ x b).coeff l) * X b by
        rw [map_sum, Finset.sum_mul]; simp [mul_assoc], sum_coeff_mul_coeff_of_isOneParameterSubgroup hγ a b k l, map_mul, map_natCast,
        mul_assoc]
  have h2 := congrArg (fun f => ((f Q).coeff k).coeff l) key
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map] at h2
  rw [h2, taylorShift_coeff_coeff]
  simp
end
section
variable {κ : Type u} [Field κ] {M : ℕ}

lemma weightLt_zero (N a : ℕ) : WeightLt N a (0 : MvPolynomial (Fin M) κ) := ⟨by simp, by simp⟩

lemma WeightLt.add {N a : ℕ} {G H : MvPolynomial (Fin M) κ} (hG : WeightLt N a G) (hH : WeightLt N a H) :
    WeightLt N a (G + H) := by
  classical
  refine ⟨(totalDegree_add G H).trans (max_le hG.1 hH.1), fun α hα => ?_⟩
  rcases Finset.mem_union.1 (support_add hα) with h | h
  exacts [hG.2 α h, hH.2 α h]

lemma WeightLt.smul {N a : ℕ} {G : MvPolynomial (Fin M) κ} (hG : WeightLt N a G) (c : κ) : WeightLt N a (c • G) :=
  ⟨(totalDegree_smul_le c G).trans hG.1, fun α hα => hG.2 α (support_smul hα)⟩

lemma WeightLt.neg {N a : ℕ} {G : MvPolynomial (Fin M) κ} (hG : WeightLt N a G) : WeightLt N a (-G) := by
  have := WeightLt.smul hG (-1); simpa using this

lemma WeightLt.sub {N a : ℕ} {G H : MvPolynomial (Fin M) κ} (hG : WeightLt N a G) (hH : WeightLt N a H) :
    WeightLt N a (G - H) := by
  rw [sub_eq_add_neg]; exact WeightLt.add hG (WeightLt.neg hH)

lemma WeightLt.mono {N a b : ℕ} {G : MvPolynomial (Fin M) κ} (hG : WeightLt N a G) (h : a ≤ b) : WeightLt N b G :=
  ⟨hG.1, fun α hα => (hG.2 α hα).trans_le h⟩

lemma weightLt_sum {N a : ℕ} {ι : Type*} (s : Finset ι) (G : ι → MvPolynomial (Fin M) κ)
    (h : ∀ i ∈ s, WeightLt N a (G i)) : WeightLt N a (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightLt_zero (κ := κ) (M := M) N a
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact WeightLt.add (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma weightLt_monomial {N a : ℕ} (α : Fin M →₀ ℕ) (hd : α.degree ≤ N) (hw : monomialWeight N α < a) :
    WeightLt N a (monomial α (1 : κ)) := by
  classical
  refine ⟨(totalDegree_monomial_le α 1).trans ?_, fun β hβ => ?_⟩
  · rw [Finsupp.degree_apply] at hd; exact hd
  · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hβ
    rw [hβ]; exact hw

variable {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}

lemma basis_weightLt_of_lt (F : WeightEchelonBasis I Cb) {b b' : Fin F.m} (h : b < b') : WeightLt F.N (monomialWeight F.N (F.α b')) (F.y b) := by
  have h1 := F.mono h
  have h2 : WeightLt F.N (monomialWeight F.N (F.α b')) (monomial (F.α b) 1 + (F.y b - monomial (F.α b) 1)) :=
    WeightLt.add (weightLt_monomial _ (F.deg b) h1) (WeightLt.mono (F.lead b) h1.le)
  simpa using h2

theorem sum_smul_basis_notMem_of_ne_zero (F : WeightEchelonBasis I Cb) (c : Fin F.m → κ) (hc : c ≠ 0) : ∑ b, c b • F.y b ∉ I := by
  classical
  intro hI
  obtain ⟨b₀, hb₀⟩ : ∃ b, c b ≠ 0 := by
    by_contra h; exact hc (funext fun b => by_contra fun hb => h ⟨b, hb⟩)
  let S := Finset.univ.filter fun b => c b ≠ 0
  have hS : S.Nonempty := ⟨b₀, by simp [S, hb₀]⟩
  let bm := S.max' hS
  have hbm : c bm ≠ 0 := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hlt : ∀ b, b ≠ bm → c b ≠ 0 → b < bm := fun b hne hb =>
    lt_of_le_of_ne (S.le_max' b (by simp [S, hb])) hne
  let G : MvPolynomial (Fin M) κ := -(F.y bm - monomial (F.α bm) 1) -
    ∑ b ∈ Finset.univ.erase bm, ((c bm)⁻¹ * c b) • F.y b
  have hG : WeightLt F.N (monomialWeight F.N (F.α bm)) G := by
    refine WeightLt.sub (WeightLt.neg (F.lead bm)) (weightLt_sum _ _ fun b hb => ?_)
    by_cases hcb : c b = 0
    · simp [hcb, weightLt_zero]
    · exact WeightLt.smul (basis_weightLt_of_lt F (hlt b (Finset.ne_of_mem_erase hb) hcb)) _
  apply F.min bm G hG
  have hsplit : ∑ b, c b • F.y b = c bm • F.y bm + ∑ b ∈ Finset.univ.erase bm, c b • F.y b :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ bm)).symm
  have : monomial (F.α bm) 1 - G = (c bm)⁻¹ • ∑ b, c b • F.y b := by
    rw [hsplit, smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hbm, one_smul]
    simp only [G, smul_smul]
    ring
  rw [this]
  exact Submodule.smul_of_tower_mem _ _ hI
end
section
variable {κ : Type u} [Field κ] {M : ℕ} {I : Ideal (MvPolynomial (Fin M) κ)}
  {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}

lemma matrix_one_apply_coeff {m : ℕ} (a l : Fin m) (n : ℕ) :
    ((1 : Matrix (Fin m) (Fin m) (Polynomial κ)) a l).coeff n =
      if n = 0 then (1 : Matrix (Fin m) (Fin m) κ) a l else 0 := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all [Polynomial.coeff_one]

theorem exists_coeff_pos_ne_zero_of_ne_one {m : ℕ} (γ : Matrix (Fin m) (Fin m) (Polynomial κ))
    (h0 : γ.map (fun f => f.coeff 0) = 1) (h1 : γ ≠ 1) :
    ∃ n a, 0 < n ∧ (fun l => (γ a l).coeff n) ≠ 0 := by
  by_contra hc
  apply h1
  ext a l n
  rw [matrix_one_apply_coeff]
  split_ifs with hn
  · subst hn; exact congrFun (congrFun h0 a) l
  · have := fun h => hc ⟨n, a, Nat.pos_of_ne_zero hn, h⟩
    by_contra h2
    exact this fun h3 => h2 (congrFun h3 l)

theorem exists_aeval_linearSubstOfMatrix_X_coeff_notMem (F : WeightEchelonBasis I Cb) (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial κ))
    (h0 : γ.map (fun f => f.coeff 0) = 1) (h1 : γ ≠ 1) :
    ∃ n a, 0 < n ∧ aeval F.y ((linearSubstOfMatrix γ (X a)).coeff n) ∉ I := by
  obtain ⟨n, a, hn, hne⟩ := exists_coeff_pos_ne_zero_of_ne_one γ h0 h1
  refine ⟨n, a, hn, ?_⟩
  rw [linearSubstOfMatrix_X_coeff, map_sum]
  simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact sum_smul_basis_notMem_of_ne_zero F _ hne
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
