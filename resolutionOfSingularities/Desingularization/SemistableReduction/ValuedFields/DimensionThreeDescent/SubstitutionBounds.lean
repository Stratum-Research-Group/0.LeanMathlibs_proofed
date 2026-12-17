import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundPresentation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WindowBases
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.PartialDerivativeBounds
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueMap
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialSubmodule
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Truncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasSubst_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P} (ha0 : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero ha0

lemma norm_coeff_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, IntegralityCondition (a s)) {f : MvPowerSeries σ P} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C :=
  Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le ha0 ha hC hf e

lemma hasBoundedCoeffs_subst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, IntegralityCondition (a s)) {f : MvPowerSeries σ P} (hf : IsBounded f) :
    IsBounded (subst a f) := by
  obtain ⟨C, hC⟩ := hf
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  exact ⟨C, norm_coeff_subst_le ha0 ha h0 hC⟩

lemma supNorm_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, IntegralityCondition (a s)) {f : MvPowerSeries σ P} (hf : IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst a f) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f :=
  supNorm_le (supNorm_nonneg f) (norm_coeff_subst_le ha0 ha (supNorm_nonneg f) (norm_coeff_le_supNorm hf))

lemma constantCoeff_subst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ P) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [MvPowerSeries.constantCoeff_subst (hasSubst_zero ha0)]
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

lemma isIntegral_X {σ : Type} (m : σ) : IntegralityCondition (X m : MvPowerSeries σ P) := by
  classical
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma isIntegral_zero {σ : Type} : IntegralityCondition (0 : MvPowerSeries σ P) := by
  intro I; simp

lemma supNorm_subst_inl {σ τ : Type} [Finite σ] [Finite τ] {f : MvPowerSeries σ P} (hf : IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  classical
  have h1 : ∀ m : σ, constantCoeff (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P) = 0 := fun m => by simp
  let κ : σ ⊕ τ → MvPowerSeries σ P := Sum.elim (fun m => X m) (fun _ => 0)
  have h2 : ∀ s, constantCoeff (κ s) = 0 := by
    intro s; cases s <;> simp [κ]
  have h2i : ∀ s, IntegralityCondition (κ s) := by
    intro s; cases s
    · exact isIntegral_X _
    · exact isIntegral_zero
  refine le_antisymm (supNorm_subst_le h1 (fun m => isIntegral_X _) hf) ?_
  have hb := hasBoundedCoeffs_subst h1 (fun m => isIntegral_X (P := P) (Sum.inl m : σ ⊕ τ)) hf
  have hκ : subst κ (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f) = f := by
    rw [subst_comp_subst_apply (hasSubst_zero h1) (hasSubst_zero h2)]
    have : (fun m : σ => subst κ (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) = fun m => X m := by
      funext m; rw [subst_X (hasSubst_zero h2)]; rfl
    rw [this, subst_self]; rfl
  calc Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst κ (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f)) := by rw [hκ]
    _ ≤ _ := supNorm_subst_le h2 h2i hb

end

section
variable {k P : Type u} [Field k] [Field P] [Algebra k P] (p : ℕ)

lemma charP_of_residueField [CharP k p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap k P).injective p

lemma charP_subring [CharP P p] (K : Subfield P) : CharP K p := by
  refine ⟨fun x => ?_⟩
  rw [← CharP.cast_eq_zero_iff P p, ← Subtype.coe_inj]
  simp

lemma charP_powerSeries [CharP P p] (ρ : Type) : CharP (MvPowerSeries ρ P) p :=
  charP_of_injective_ringHom (f := (C : P →+* MvPowerSeries ρ P)) C_injective p

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  (K : Subfield P) {j : ℕ} (u : Fin j → K) {ρ : Type}

lemma pow_mem_closure (hu : (∀ x : K, ∃ a : (Fin j → Fin p) → K, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p))
    (N : ℕ) (c : K) :
    c ∈ AddSubgroup.closure {x : K | ∃ e ∈ Subring.closure (Set.range u), ∃ b : K, x = e * b ^ p ^ N} := by
  have : CharP K p := charP_subring p K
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

lemma ringHom_eq_of_comp_eq (hu : (∀ x : K, ∃ a : (Fin j → Fin p) → K, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p))
    (A B : K →+* MvPowerSeries ρ P) (hAB : ∀ m, A (u m) = B (u m))
    (hc : ∀ c, constantCoeff (A c) = constantCoeff (B c)) : A = B := by
  classical
  have : CharP (MvPowerSeries ρ P) p := charP_powerSeries p ρ
  have hS : ∀ e ∈ Subring.closure (Set.range u), A e = B e := by
    intro e he
    have : Subring.closure (Set.range u) ≤ A.eqLocus B :=
      Subring.closure_le.2 (by rintro _ ⟨m, rfl⟩; exact hAB m)
    exact this he
  have hsupp : ∀ N (c : K), support (p ^ N) (A c - B c) := by
    intro N c
    refine AddSubgroup.closure_induction (p := fun x _ => support (p ^ N) (A x - B x)) ?_ ?_ ?_ ?_
      (pow_mem_closure K u hu N c)
    · rintro x ⟨e, he, b, rfl⟩
      rw [map_mul, map_mul, map_pow, map_pow, hS e he, ← mul_sub, ← sub_pow_char_pow]
      refine support.mul_left ?_ _
      have h1 : support 1 (A b - B b) := by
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

lemma standardPart_C (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.taylorExpansion_coeff, constantCoeff_C]; simp

lemma taylor_expansion (hT : taylorPullback.{u} p) (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) :
    ∃ tay' : T.K' →+* MvPowerSeries (Fin j) T.K', (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧
      ∀ c : T.K', T.taylorExpansion ⟨c, T.le₂ c.2⟩ = subst T.st (map T.K'.subtype (tay' c)) := by
  have : CharP T.K' p := charP_subring p T.K'
  obtain ⟨tay', hc, hg, hle, -⟩ := hT T.K' j T.u T.opb
  refine ⟨tay', hle, ?_⟩
  have hst := hasSubst_zero (standardPart_C T)
  let A : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylorExpansion.comp (Subfield.inclusion T.le₂)
  let B : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (substAlgHom hst).toRingHom.comp ((MvPowerSeries.map T.K'.subtype).comp tay')
  have hAB : A = B := by
    refine ringHom_eq_of_comp_eq T.K' T.u T.opb.1 A B (fun m => ?_) (fun c => ?_)
    · simp only [A, B, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        coe_substAlgHom, hg m, map_add, map_C, map_X, subst_C, subst_X hst]
      have := T.st_eq m
      rw [this]; simp; rfl
    · simp only [A, B, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        coe_substAlgHom, constantCoeff_subst (standardPart_C T)]
      rw [T.taylorExpansion_coeff]
      simp [hc]; rfl
  intro c
  have := congrArg (fun f => f c) hAB
  simp only [A, B, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom] at this
  exact this

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator
