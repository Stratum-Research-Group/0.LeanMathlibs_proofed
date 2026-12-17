import Mathlib
import Foliation.CodimOne.ClosedForms.LogFrobeniusProjection
import Foliation.CodimOne.PowerSeries.SumVariablesIterated
namespace Foliation.CodimOne.ClosedForms end Foliation.CodimOne.ClosedForms

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms.LogFrobenius

noncomputable section

section Gen

variable {K : Type u} [Field K]

def transportDerivation {A A' : Type*} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A'] (e : A ≃ₐ[K] A')
    (D : Derivation K A A) : Derivation K A' A' where
  toFun a := e (D (e.symm a))
  map_add' a b := by simp
  map_smul' c a := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    show e (D (e.symm (a * b))) = a • e (D (e.symm b)) + b • e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

@[simp] theorem transportDerivation_apply {A A' : Type*} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A']
    (e : A ≃ₐ[K] A') (D : Derivation K A A) (a : A') : transportDerivation e D a = e (D (e.symm a)) := rfl

variable {τ : Type v} {α : Type w}

theorem extendVariables_eq_rename (g : MvPowerSeries τ K) :
    extendVariables K (α := α) g = rename (Function.Embedding.inl : τ ↪ τ ⊕ α) g := by
  rw [extendVariables, rename_eq_subst]; rfl

theorem killCompl_extendVariables (g : MvPowerSeries τ K) :
    killCompl (Function.Embedding.inl : τ ↪ τ ⊕ α) (extendVariables K (α := α) g) = g := by
  rw [extendVariables_eq_rename, killCompl_rename_app]

theorem mapDomain_inl_eq_sumElim (y : τ →₀ ℕ) :
    Finsupp.mapDomain (Sum.inl : τ → τ ⊕ α) y = Finsupp.sumElim y 0 := by
  ext (i | i)
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]; simp
  · rw [Finsupp.mapDomain_notin_range]
    · simp
    · rintro ⟨j, hj⟩; cases hj

open Classical in
theorem coeff_extendVariables (g : MvPowerSeries τ K) (d : τ →₀ ℕ) (e : α →₀ ℕ) :
    coeff (Finsupp.sumElim d e) (extendVariables K (α := α) g) = if e = 0 then coeff d g else 0 := by
  rw [extendVariables_eq_rename]
  split_ifs with he
  · subst he
    have : Finsupp.sumElim d (0 : α →₀ ℕ) = Finsupp.embDomain (Function.Embedding.inl : τ ↪ τ ⊕ α) d := by
      rw [Finsupp.embDomain_eq_mapDomain]; exact (mapDomain_inl_eq_sumElim d).symm
    rw [this, coeff_embDomain_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    have hy' : Finsupp.sumElim y 0 = Finsupp.sumElim d e := by
      rw [← mapDomain_inl_eq_sumElim]; exact hy
    exact he ((sumElim_inj.mp hy').2).symm

variable [CharZero K]

theorem pderiv_inr_zero_extendVariables (g : MvPowerSeries τ K) :
    MvPowerSeries.pderiv (R := K) (Sum.inr 0) (extendVariables K (α := Fin 1) g) = 0 := by
  ext n
  rw [coeff_pderiv, map_zero]
  rw [← sumElim_sumFinsuppEquivProdFinsupp n]
  have hs : Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp n).1 (Finsupp.sumFinsuppEquivProdFinsupp n).2 +
      Finsupp.single (Sum.inr 0) 1 = Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp n).1
        ((Finsupp.sumFinsuppEquivProdFinsupp n).2 + Finsupp.single 0 1) := by
    rw [← Finsupp.sumElim_zero_single, ← Finsupp.sumElim_add, add_zero]
  rw [hs, coeff_extendVariables, if_neg]
  · simp
  · intro h
    have := congrArg (fun e : Fin 1 →₀ ℕ => e 0) h
    simp at this

theorem eq_extendVariables_of_pderiv_inr_zero_eq_zero (h : MvPowerSeries (τ ⊕ Fin 1) K) (hh : MvPowerSeries.pderiv (R := K) (Sum.inr 0) h = 0) :
    h = extendVariables K (α := Fin 1) (killCompl (Function.Embedding.inl : τ ↪ τ ⊕ Fin 1) h) := by
  ext n
  rw [← sumElim_sumFinsuppEquivProdFinsupp n, coeff_extendVariables]
  set d := (Finsupp.sumFinsuppEquivProdFinsupp n).1
  set e := (Finsupp.sumFinsuppEquivProdFinsupp n).2
  split_ifs with he
  · rw [he, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
    show coeff (Finsupp.sumElim d 0) h = coeff (Finsupp.mapDomain Sum.inl d) h
    rw [mapDomain_inl_eq_sumElim]
  · have he0 : e 0 ≠ 0 := by
      intro h0; apply he; exact Finsupp.ext fun i => by fin_cases i; simpa using h0
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero he0
    set e' : Fin 1 →₀ ℕ := Finsupp.single 0 k
    have hee : e = e' + Finsupp.single 0 1 := by
      exact Finsupp.ext fun i => by fin_cases i; simp [e', hk]
    have hs : Finsupp.sumElim d e = Finsupp.sumElim d e' + Finsupp.single (Sum.inr 0) 1 := by
      rw [hee, ← Finsupp.sumElim_zero_single, ← Finsupp.sumElim_add, add_zero]
    have := congrArg (coeff (Finsupp.sumElim d e')) hh
    rw [coeff_pderiv, map_zero, ← hs] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exfalso
      have h2 : ((Finsupp.sumElim d e') (Sum.inr 0) : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
      exact h2 h1

end Gen

section Psi

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c a : ℕ}

def _root_.Foliation.CodimOne.ClosedForms.straighteningInclusionAlgHom (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) :
    MvPowerSeries (B ⊕ Fin c) K →ₐ[K] MvPowerSeries σ K :=
  Ψ.symm.toAlgHom.comp (rename (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a))

theorem straighteningInclusion_eq_straighteningInclusionAlgHom (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (g : MvPowerSeries (B ⊕ Fin c) K) : straighteningInclusion Ψ g = straighteningInclusionAlgHom Ψ g := by
  rw [straighteningInclusion, extendVariables_eq_rename]; rfl

theorem equiv_apply_straighteningInclusion (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (g : MvPowerSeries (B ⊕ Fin c) K) : Ψ (straighteningInclusion Ψ g) = extendVariables K (α := Fin a) g := by
  rw [straighteningInclusion, AlgEquiv.apply_symm_apply]

theorem killCompl_equiv_apply_straighteningInclusion (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (g : MvPowerSeries (B ⊕ Fin c) K) :
    killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ (straighteningInclusion Ψ g)) = g := by
  rw [equiv_apply_straighteningInclusion, killCompl_extendVariables]

theorem straighteningInclusion_injective (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) :
    Function.Injective (straighteningInclusion Ψ) := by
  intro g h hgh
  rw [← killCompl_equiv_apply_straighteningInclusion Ψ g, hgh, killCompl_equiv_apply_straighteningInclusion]

theorem straighteningInclusion_X (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) (j : B ⊕ Fin c) :
    straighteningInclusion Ψ (X j) = Ψ.symm (X (Sum.inl j)) := by
  rw [straighteningInclusion, extendVariables_eq_rename, rename_X]; rfl

theorem derivation_eq_zero_of_kills_adjoinedVariable_straighteningInclusion (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hw : ∀ t, E (adjoinedVariable Ψ t) = 0)
    (hg : ∀ j, E (straighteningInclusion Ψ (X j)) = 0) : E = 0 := by
  have h := derivation_eq_zero_of_X (transportDerivation Ψ E) (fun t => by
    rcases t with j | s
    · rw [transportDerivation_apply, ← straighteningInclusion_X, hg, map_zero]
    · rw [transportDerivation_apply]
      have : E (Ψ.symm (X (Sum.inr s))) = 0 := hw s
      rw [this, map_zero])
  refine Derivation.ext fun f => ?_
  have := congrArg (fun E' : Derivation K _ _ => E' (Ψ f)) h
  simp only [transportDerivation_apply, AlgEquiv.symm_apply_apply, Derivation.zero_apply, map_eq_zero_iff _ Ψ.injective] at this
  simpa using this

variable [CharZero K]

theorem apply_eq_zero_iff_exists_straighteningInclusion (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin 1) K)
    (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hΨD : ∀ f, Ψ (D f) = MvPowerSeries.pderiv (R := K) (Sum.inr 0) (Ψ f)) (f : MvPowerSeries σ K) :
    D f = 0 ↔ ∃ g, f = straighteningInclusion Ψ g := by
  constructor
  · intro h
    refine ⟨killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin 1) (Ψ f), ?_⟩
    have h2 : MvPowerSeries.pderiv (R := K) (Sum.inr 0) (Ψ f) = 0 := by rw [← hΨD, h, map_zero]
    rw [straighteningInclusion, ← eq_extendVariables_of_pderiv_inr_zero_eq_zero _ h2, AlgEquiv.symm_apply_apply]
  · rintro ⟨g, rfl⟩
    have : Ψ (D (straighteningInclusion Ψ g)) = 0 := by rw [hΨD, equiv_apply_straighteningInclusion, pderiv_inr_zero_extendVariables]
    exact (map_eq_zero_iff _ Ψ.injective).mp this

end Psi

section Construct

variable {K : Type u} [Field K] [CharZero K] {σ : Type v} [Fintype σ] [DecidableEq σ]

def linearCoeff (f : MvPowerSeries σ K) (j : σ) : K := constantCoeff (MvPowerSeries.pderiv (R := K) j f)

theorem sub_sum_linearCoeff_mem_sq (f : MvPowerSeries σ K) (h0 : constantCoeff f = 0) :
    f - ∑ j, C (linearCoeff f j) * X j ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ K) * IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
  apply mem_maximalIdeal_sq_of_linearPart_eq_zero
  · simp [h0]
  · intro k
    rw [map_sub, map_sub, constantCoeff_pderiv_sum]
    simp [linearCoeff, constantCoeff_pderiv_mul, constantCoeff_pderiv_X]

theorem exists_linearCoeff_ne_zero_not_mem_boundary {B : Finset σ}
    {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))} {ρ : ℕ}
    [IsAlgClosed K] (hTT : IsFreeInvolutiveLogModule K B TT ρ) {D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)}
    (hD : D ∈ TT) {w : MvPowerSeries σ K} (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) :
    ∃ j0, j0 ∉ B ∧ linearCoeff w j0 ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have h := (isFreeInvolutiveLogModule_normalize_of_isUnit_apply K σ B TT ρ hTT D hD w hw 1 (by rw [hDw, Units.val_one])).1
  apply h
  have hq := sub_sum_linearCoeff_mem_sq w (PowerSeries.constantCoeff_eq_zero_of_mem_maximalIdeal w hw)
  have hs : ∑ j, C (linearCoeff w j) * X j ∈ Ideal.span (Set.range fun b : B => (X (b : σ) : MvPowerSeries σ K)) := by
    refine Ideal.sum_mem _ fun j _ => ?_
    by_cases hj : j ∈ B
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rw [hcon j hj, map_zero, MulZeroClass.zero_mul]; exact Ideal.zero_mem _
  have : w = (w - ∑ j, C (linearCoeff w j) * X j) + ∑ j, C (linearCoeff w j) * X j := by ring
  rw [this]
  exact Submodule.add_mem_sup (by rwa [pow_two]) hs

variable (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (w : MvPowerSeries σ K)

def straighteningCoords (j0 : σ) : σ → MvPowerSeries σ K := fun j => if j = j0 then w else taylorProjection K D w (X j)

variable {D w}

theorem phiSeries_mem_maximalIdeal (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (f : MvPowerSeries σ K)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :
    taylorProjection K D w f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
  have h1 := phiSeries_sub_self_mem_span (D := D) hw f
  have h2 : Ideal.span {w} ≤ IsLocalRing.maximalIdeal (MvPowerSeries σ K) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hw
  have : taylorProjection K D w f = (taylorProjection K D w f - f) + f := by ring
  rw [this]; exact Ideal.add_mem _ (h2 h1) hf

theorem isFormalCoordinateSystem_straighteningCoords (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (j0 : σ) (hj0 : linearCoeff w j0 ≠ 0) :
    IsFormalCoordinateSystem (straighteningCoords D w j0) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    show straighteningCoords D w j0 j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)
    unfold straighteningCoords
    split_ifs
    · exact hw
    · exact phiSeries_mem_maximalIdeal hw _ (PowerSeries.mem_maximalIdeal_of_constantCoeff_eq_zero _ (constantCoeff_X j))
  · have hfg : (IsLocalRing.maximalIdeal (MvPowerSeries σ K)).FG := by
      rw [maximalIdeal_eq_span_X]; exact Submodule.fg_span (Set.finite_range _)
    have hjac : IsLocalRing.maximalIdeal (MvPowerSeries σ K) ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac ?_
    conv_lhs => rw [maximalIdeal_eq_span_X]
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hw_in : w ∈ Ideal.span (Set.range (straighteningCoords D w j0)) := Ideal.subset_span ⟨j0, if_pos rfl⟩
    have hXi : ∀ i, i ≠ j0 → (X i : MvPowerSeries σ K) ∈ Ideal.span (Set.range (straighteningCoords D w j0)) := fun i hi => by
      have h1 : straighteningCoords D w j0 i = taylorProjection K D w (X i) := if_neg hi
      have h2 := phiSeries_sub_self_mem_span (D := D) hw (X i)
      have h3 : Ideal.span {w} ≤ Ideal.span (Set.range (straighteningCoords D w j0)) := (Ideal.span_singleton_le_iff_mem _).mpr hw_in
      have : (X i : MvPowerSeries σ K) = taylorProjection K D w (X i) - (taylorProjection K D w (X i) - X i) := by ring
      rw [this]
      exact sub_mem (Ideal.subset_span ⟨i, h1⟩) (h3 h2)
    by_cases hi : i = j0
    · subst hi
      have hy : C (linearCoeff w i)⁻¹ * (w - ∑ j ∈ Finset.univ.erase i, C (linearCoeff w j) * X j) ∈
          Ideal.span (Set.range (straighteningCoords D w i)) :=
        Ideal.mul_mem_left _ _ (sub_mem hw_in (Ideal.sum_mem _ fun j hj =>
          Ideal.mul_mem_left _ _ (hXi j (Finset.ne_of_mem_erase hj))))
      have hq := sub_sum_linearCoeff_mem_sq w (PowerSeries.constantCoeff_eq_zero_of_mem_maximalIdeal w hw)
      have hr : X i - C (linearCoeff w i)⁻¹ * (w - ∑ j ∈ Finset.univ.erase i, C (linearCoeff w j) * X j) ∈
          IsLocalRing.maximalIdeal (MvPowerSeries σ K) • IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
        rw [smul_eq_mul]
        have hinv : (C (linearCoeff w i)⁻¹ : MvPowerSeries σ K) * C (linearCoeff w i) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hj0, map_one]
        have : X i - C (linearCoeff w i)⁻¹ * (w - ∑ j ∈ Finset.univ.erase i, C (linearCoeff w j) * X j) =
            -(C (linearCoeff w i)⁻¹) * (w - ∑ j, C (linearCoeff w j) * X j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          linear_combination (-(X i : MvPowerSeries σ K)) * hinv
        rw [this]
        exact Ideal.mul_mem_left _ _ hq
      have : (X i : MvPowerSeries σ K) = C (linearCoeff w i)⁻¹ * (w - ∑ j ∈ Finset.univ.erase i, C (linearCoeff w j) * X j) +
          (X i - C (linearCoeff w i)⁻¹ * (w - ∑ j ∈ Finset.univ.erase i, C (linearCoeff w j) * X j)) := by ring
      rw [SetLike.mem_coe, this]
      exact Submodule.add_mem_sup hy hr
    · exact Submodule.mem_sup_left (hXi i hi)

def numCompletingParams (B : Finset σ) (j0 : σ) : ℕ := Fintype.card {j : σ // j ∉ B ∧ j ≠ j0}

def completingIndexEquiv (B : Finset σ) (j0 : σ) : Fin (numCompletingParams B j0) ≃ {j : σ // j ∉ B ∧ j ≠ j0} :=
  (Fintype.equivFin _).symm

def straightenedIndexMap (B : Finset σ) (j0 : σ) : (B ⊕ Fin (numCompletingParams B j0)) ⊕ Fin 1 → σ :=
  Sum.elim (Sum.elim (fun b => (b : σ)) (fun t => (completingIndexEquiv B j0 t).1)) (fun _ => j0)

theorem straightenedIndexMap_bijective (B : Finset σ) (j0 : σ) (hj0 : j0 ∉ B) : Function.Bijective (straightenedIndexMap B j0) := by
  constructor
  · rintro ((b | t) | s) ((b' | t') | s') h <;> simp only [straightenedIndexMap, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (congrArg _ (Subtype.ext h))
    · exact absurd (h ▸ b.2) (completingIndexEquiv B j0 t').2.1
    · exact absurd (h ▸ b.2) hj0
    · exact absurd (h ▸ b'.2) (completingIndexEquiv B j0 t).2.1
    · exact congrArg _ (congrArg _ ((completingIndexEquiv B j0).injective (Subtype.ext h)))
    · exact absurd h (completingIndexEquiv B j0 t).2.2
    · exact absurd (h ▸ b'.2) hj0
    · exact absurd h.symm (completingIndexEquiv B j0 t').2.2
    · exact congrArg _ (Subsingleton.elim s s')
  · intro j
    by_cases hB : j ∈ B
    · exact ⟨Sum.inl (Sum.inl ⟨j, hB⟩), rfl⟩
    · by_cases h0 : j = j0
      · exact ⟨Sum.inr 0, h0.symm⟩
      · refine ⟨Sum.inl (Sum.inr ((completingIndexEquiv B j0).symm ⟨j, hB, h0⟩)), ?_⟩
        simp [straightenedIndexMap]

theorem phiSeries_X_eq_unit_mul_of_logarithmic (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (j : σ)
    (hj : D (X j) ∈ Ideal.span {(X j : MvPowerSeries σ K)}) :
    ∃ e : MvPowerSeries σ K, IsUnit e ∧ taylorProjection K D w (X j) = e * X j := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hj
  let cs : ℕ → MvPowerSeries σ K := fun n => Nat.rec 1 (fun _ a => D a + c * a) n
  have hcs0 : cs 0 = 1 := rfl
  have hcsS : ∀ n, cs (n + 1) = D (cs n) + c * cs n := fun n => rfl
  have hiter : ∀ n, (⇑D)^[n] (X j) = X j * cs n := by
    intro n
    induction n with
    | zero => simp [hcs0]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hc, hcsS]
      ring
  let g : ℕ → MvPowerSeries σ K := fun n => C ((n.factorial : K))⁻¹ * ((-w) ^ n * cs n)
  have hg : ∀ n, g n ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n := fun n =>
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hw) n))
  refine ⟨adicSum g, ?_, ?_⟩
  · rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_adicSum]
    simp [g, hcs0]
  · refine sub_eq_zero.mp (eq_zero_of_forall_mem_pow _ fun N => ?_)
    have h1 := phiSeries_sub_sum_range_mem_pow (D := D) hw (X j) N
    have h2 : X j * (adicSum g - ∑ n ∈ Finset.range N, g n) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N :=
      Ideal.mul_mem_left _ _ (adicSum_sub_sum_range_mem_pow g hg N)
    have h3 : ∑ n ∈ Finset.range N, exponentialFlowTerm D w (X j) n = X j * ∑ n ∈ Finset.range N, g n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [exponentialFlowTerm, g, hiter]
      ring
    have := sub_mem h1 h2
    convert this using 1
    rw [h3]; ring

theorem exists_straightening_of_apply_eq_one {B : Finset σ}
    {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))} {ρ : ℕ}
    [IsAlgClosed K] (hTT : IsFreeInvolutiveLogModule K B TT ρ) (hD : D ∈ TT)
    (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) :
    ∃ (c : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin 1) K),
      Ψ w = X (Sum.inr 0) ∧
      (∀ b : B, Ψ (taylorProjection K D w (X (b : σ))) = X (Sum.inl (Sum.inl b)) ∧
        ∃ e : MvPowerSeries σ K, IsUnit e ∧ taylorProjection K D w (X (b : σ)) = e * X (b : σ)) ∧
      (∃ v : Fin c → MvPowerSeries σ K, ∀ t, Ψ (taylorProjection K D w (v t)) = X (Sum.inl (Sum.inr t))) ∧
      (∀ f, Ψ (D f) = MvPowerSeries.pderiv (R := K) (Sum.inr 0) (Ψ f)) := by
  obtain ⟨j0, hj0B, hj0⟩ := exists_linearCoeff_ne_zero_not_mem_boundary hTT hD hw hDw
  obtain ⟨e, _, heX⟩ := coordSubstIsAutomorphism K σ (straighteningCoords D w j0) (isFormalCoordinateSystem_straighteningCoords hw j0 hj0)
  set ε := Equiv.ofBijective _ (straightenedIndexMap_bijective B j0 hj0B)
  set Θ : MvPowerSeries ((B ⊕ Fin (numCompletingParams B j0)) ⊕ Fin 1) K ≃ₐ[K] MvPowerSeries σ K :=
    (renameEquiv K ε).trans e with hΘ
  have hΘX : ∀ t, Θ (X t) = straighteningCoords D w j0 (straightenedIndexMap B j0 t) := fun t => by
    rw [hΘ, AlgEquiv.trans_apply]
    show e (rename (⇑ε) (X t)) = _
    rw [rename_X, heX]; rfl
  have hsymm : ∀ t f, Θ.symm f = X t ↔ f = straighteningCoords D w j0 (straightenedIndexMap B j0 t) := fun t f => by
    rw [AlgEquiv.symm_apply_eq, hΘX]
  refine ⟨numCompletingParams B j0, Θ.symm, ?_, fun b => ⟨?_, ?_⟩, ⟨fun t => X (completingIndexEquiv B j0 t).1, fun t => ?_⟩, ?_⟩
  · rw [hsymm]; simp [straighteningCoords, straightenedIndexMap]
  · rw [hsymm]
    have : (b : σ) ≠ j0 := fun h => hj0B (h ▸ b.2)
    simp [straighteningCoords, straightenedIndexMap, this]
  · exact phiSeries_X_eq_unit_mul_of_logarithmic hw _ ((hTT.1 hD) b)
  · rw [hsymm]
    simp [straighteningCoords, straightenedIndexMap, (completingIndexEquiv B j0 t).2.2]
  · have hE : transportDerivation Θ.symm D - MvPowerSeries.pderiv (R := K) (Sum.inr 0) = 0 := by
      apply derivation_eq_zero_of_X
      intro t
      rw [Derivation.sub_apply, transportDerivation_apply, AlgEquiv.symm_symm, hΘX]
      rcases t with j | s
      · have hne : straightenedIndexMap B j0 (Sum.inl j) ≠ j0 := by
          rcases j with b | t
          · exact fun h => hj0B (h ▸ b.2)
          · exact (completingIndexEquiv B j0 t).2.2
        rw [straighteningCoords, if_neg hne, apply_phiSeries_eq_zero hw hDw, map_zero, pderiv_X_of_ne (by simp), sub_zero]
      · rw [Fin.fin_one_eq_zero s]
        simp [straighteningCoords, straightenedIndexMap, hDw]
    intro f
    have := congrArg (fun E : Derivation K _ _ => E (Θ.symm f)) hE
    simp only [Derivation.sub_apply, transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
      Derivation.zero_apply, sub_eq_zero] at this
    exact this

end Construct

end

end Foliation.CodimOne.ClosedForms.LogFrobenius
