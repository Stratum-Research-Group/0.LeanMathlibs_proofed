import Desingularization.SemistableReduction.AdditivePolynomials.IntegralClassesAndOrbits
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies
import Desingularization.SemistableReduction.TaylorPolydiscs.HullPointsJacobian
import Desingularization.SemistableReduction.TaylorPolydiscs.ValuationResidue
import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionMultiplicativity
import Desingularization.SemistableReduction.LevelSubgroups.RestrictedPowerSeries
import Desingularization.CompleteValuedFields.TruncBoxSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasSubst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P} (ha0 : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero ha0

lemma norm_coeff_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ P} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C :=
  Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.norm_coeff_subst_le ha0 ha hC hf e

lemma isBdd_subst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a f) := by
  obtain ⟨C, hC⟩ := hf
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  exact ⟨C, norm_coeff_subst_le ha0 ha h0 hC⟩

lemma supNorm_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (norm_coeff_subst_le ha0 ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf))

lemma constantCoeff_subst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ P) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_eq_zero ha0)]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have : ∃ s, d s ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    obtain ⟨s, hs⟩ := this
    rw [smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [map_finsuppProd]
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) (by simp only; rw [map_pow, ha0, zero_pow hs])

lemma coeffsNormLeOne_X {σ : Type} (m : σ) : CoeffsNormLeOne (X m : MvPowerSeries σ P) := by
  classical
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma coeffsNormLeOne_zero {σ : Type} : CoeffsNormLeOne (0 : MvPowerSeries σ P) := by
  intro I; simp

lemma supNorm_subst_X_inl {σ τ : Type} [Finite σ] [Finite τ] {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  have h1 : ∀ m : σ, constantCoeff (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P) = 0 := fun m => by simp
  let κ : σ ⊕ τ → MvPowerSeries σ P := Sum.elim (fun m => X m) (fun _ => 0)
  have h2 : ∀ s, constantCoeff (κ s) = 0 := by
    intro s; cases s <;> simp [κ]
  have h2i : ∀ s, CoeffsNormLeOne (κ s) := by
    intro s; cases s
    · exact coeffsNormLeOne_X _
    · exact coeffsNormLeOne_zero
  refine le_antisymm (supNorm_subst_le h1 (fun m => coeffsNormLeOne_X _) hf) ?_
  have hb := isBdd_subst h1 (fun m => coeffsNormLeOne_X (P := P) (Sum.inl m : σ ⊕ τ)) hf
  have hκ : subst κ (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f) = f := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero h1) (hasSubst_of_constantCoeff_eq_zero h2)]
    have : (fun m : σ => subst κ (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) = fun m => X m := by
      funext m; rw [subst_X (hasSubst_of_constantCoeff_eq_zero h2)]; rfl
    rw [this, subst_self]; rfl
  calc Desingularization.NonarchimedeanAnalysis.supNorm f = Desingularization.NonarchimedeanAnalysis.supNorm (subst κ (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f)) := by rw [hκ]
    _ ≤ _ := supNorm_subst_le h2 h2i hb

end

section
variable {k P : Type u} [Field k] [Field P] [Algebra k P] (p : ℕ)

lemma charP_of_charP_scalars [CharP k p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap k P).injective p

lemma charP_subfield [CharP P p] (K : Subfield P) : CharP K p := by
  refine ⟨fun x => ?_⟩
  rw [← CharP.cast_eq_zero_iff P p, ← Subtype.coe_inj]
  simp

lemma charP_mvPowerSeries [CharP P p] (ρ : Type) : CharP (MvPowerSeries ρ P) p :=
  charP_of_injective_ringHom (f := (C : P →+* MvPowerSeries ρ P)) C_injective p

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  (K : Subfield P) {j : ℕ} (u : Fin j → K) {ρ : Type}

lemma mem_addSubgroupClosure_pBasis_mul_pow (hu : (∀ x : K, ∃ a : (Fin j → Fin p) → K, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p))
    (N : ℕ) (c : K) :
    c ∈ AddSubgroup.closure {x : K | ∃ e ∈ Subring.closure (Set.range u), ∃ b : K, x = e * b ^ p ^ N} := by
  have : CharP K p := charP_subfield p K
  induction N generalizing c with
  | zero => exact AddSubgroup.subset_closure ⟨1, one_mem _, c, by simp⟩
  | succ N ih =>
    refine AddSubgroup.closure_induction (p := fun x _ => x ∈ AddSubgroup.closure
      {x : K | ∃ e ∈ Subring.closure (Set.range u), ∃ b : K, x = e * b ^ p ^ (N + 1)}) ?_ ?_ ?_ ?_ (ih c)
    · rintro x ⟨e, he, b, rfl⟩
      obtain ⟨a, ha⟩ := hu b
      rw [ha, sum_pow_char_pow, Finset.mul_sum]
      refine AddSubgroup.sum_mem _ fun I _ => AddSubgroup.subset_closure ⟨e * (∏ m, u m ^ (I m : ℕ)) ^ p ^ N,
        mul_mem he (pow_mem (prod_mem fun m _ => pow_mem (Subring.subset_closure (Set.mem_range_self m)) _) _), a I, ?_⟩
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ']
    · exact zero_mem _
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro x _ hx; exact neg_mem hx

lemma ringHom_ext_of_pBasis (hu : (∀ x : K, ∃ a : (Fin j → Fin p) → K, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p))
    (A B : K →+* MvPowerSeries ρ P) (hAB : ∀ m, A (u m) = B (u m))
    (hc : ∀ c, constantCoeff (A c) = constantCoeff (B c)) : A = B := by
  classical
  have : CharP (MvPowerSeries ρ P) p := charP_mvPowerSeries p ρ
  have hS : ∀ e ∈ Subring.closure (Set.range u), A e = B e := by
    intro e he
    have : Subring.closure (Set.range u) ≤ A.eqLocus B :=
      Subring.closure_le.2 (by rintro _ ⟨m, rfl⟩; exact hAB m)
    exact this he
  have hsupp : ∀ N (c : K), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (A c - B c) := by
    intro N c
    refine AddSubgroup.closure_induction (p := fun x _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (A x - B x)) ?_ ?_ ?_ ?_
      (mem_addSubgroupClosure_pBasis_mul_pow K u hu N c)
    · rintro x ⟨e, he, b, rfl⟩
      rw [map_mul, map_mul, map_pow, map_pow, hS e he, ← mul_sub, ← sub_pow_char_pow]
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left ?_ _
      have h1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 (A b - B b) := by
        intro J hJ
        have : J = 0 := by
          ext m; have := (Finsupp.degree_eq_zero_iff J).1 (by omega); simp [this]
        subst this; rw [coeff_zero_eq_constantCoeff_apply, map_sub, hc, sub_self]
      simpa using h1.pow (p ^ N)
    · intro J _; simp
    · intro x y _ _ hx hy; rw [map_add, map_add, add_sub_add_comm]; exact hx.add hy
    · intro x _ hx J hJ; rw [map_neg, map_neg, neg_sub_neg, ← neg_sub, map_neg, hx J hJ, neg_zero]
  ext c J
  obtain ⟨N, hN⟩ : ∃ N, J.degree < p ^ N := ⟨J.degree, Nat.lt_pow_self hp.out.one_lt⟩
  have := hsupp N c J hN
  rwa [map_sub, sub_eq_zero] at this

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

lemma constantCoeff_toDisc (T : TangentSetting p η n n' j) (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C]; simp

lemma exists_taylor_coeffField_eq_subst_toDisc (hT : ExistsTaylorMap.{u} p) (T : TangentSetting p η n n' j) :
    ∃ tay' : T.K' →+* MvPowerSeries (Fin j) T.K', (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧
      ∀ c : T.K', T.taylor ⟨c, T.le₂ c.2⟩ = subst T.st (map T.K'.subtype (tay' c)) := by
  have : CharP T.K' p := charP_subfield p T.K'
  obtain ⟨tay', hc, hg, hle, -⟩ := hT T.K' j T.u T.opb
  refine ⟨tay', hle, ?_⟩
  have hst := hasSubst_of_constantCoeff_eq_zero (constantCoeff_toDisc T)
  let A : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylor.comp (Subfield.inclusion T.le₂)
  let B : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (substAlgHom hst).toRingHom.comp ((MvPowerSeries.map T.K'.subtype).comp tay')
  have hAB : A = B := by
    refine ringHom_ext_of_pBasis T.K' T.u T.opb.1 A B (fun m => ?_) (fun c => ?_)
    · simp only [A, B, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        coe_substAlgHom, hg m, map_add, map_C, map_X, subst_C, subst_X hst]
      have := T.st_eq m
      rw [this]; simp; rfl
    · simp only [A, B, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        coe_substAlgHom, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_toDisc T)]
      rw [T.constantCoeff_taylor]
      simp [hc]; rfl
  intro c
  have := congrArg (fun f => f c) hAB
  simp only [A, B, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom] at this
  exact this

end
end Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry
