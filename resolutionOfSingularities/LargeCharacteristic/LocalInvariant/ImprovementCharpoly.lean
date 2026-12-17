import Mathlib

noncomputable section

namespace LargeCharacteristic

namespace LocalInvariant

open Polynomial Module

universe u

section CharpolyMul

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem improvementCharpoly_charpoly_eq_mul (W : Submodule K V) (e : V →ₗ[K] V)
    (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  classical
  let bW := Module.Free.chooseBasis K W
  let bQ := Module.Free.chooseBasis K (V ⧸ W)
  let b := Module.Basis.sumQuot bW bQ
  let A := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix (Module.Free.ChooseBasisIndex K W) (Module.Free.ChooseBasisIndex K (V ⧸ W)) K :=
    Matrix.of fun i l ↦ (b.repr (e (b (Sum.inr l)))) (Sum.inl i)
  let D := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  have hb : LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        simp only [b, Module.Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A,
          LinearMap.toMatrix_apply]
        apply Module.Basis.sumQuot_repr_inl_of_mem
      | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr j =>
      cases v with
      | inl k =>
        suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact he (Submodule.coe_mem (bW k))
      | inr l =>
        simp only [LinearMap.toMatrix_apply, Module.Basis.sumQuot_repr_inr,
          Matrix.fromBlocks_apply₂₂, b, D]
        rw [← Module.Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
        simp
  rw [← LinearMap.charpoly_toMatrix e b, hb, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

end CharpolyMul

theorem improvementCharpoly_charpoly_lmul_root {K : Type*} [Field K] {π : K[X]} (hπ : π.Monic)
    [Module.Finite K (AdjoinRoot π)] :
    (Algebra.lmul K (AdjoinRoot π) (AdjoinRoot.root π)).charpoly = π := by
  let pb := AdjoinRoot.powerBasis' hπ
  have h := charpoly_leftMulMatrix pb
  rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix] at h
  have hg : pb.gen = AdjoinRoot.root π := rfl
  rw [hg, AdjoinRoot.minpoly_root hπ.ne_zero, hπ.leadingCoeff, inv_one, C_1, mul_one] at h
  exact h

section Quotient

variable {K K'' : Type*} [Field K] [Field K''] {χ : K[X]} [Algebra K'' (AdjoinRoot χ)]

theorem improvementCharpoly_aeval_apply (M : Type*) [AddCommGroup M] [Module (AdjoinRoot χ) M]
    [Module K M] [IsScalarTower K (AdjoinRoot χ) M] (p : K[X]) (m : M) :
    aeval (Algebra.lsmul K K M (AdjoinRoot.root χ)) p m = AdjoinRoot.mk χ p • m := by
  rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq]
  rfl

theorem improvementCharpoly_exists_root (M : Type*) [AddCommGroup M] [Module (AdjoinRoot χ) M]
    [Module K M] [IsScalarTower K (AdjoinRoot χ) M] [FiniteDimensional K M] [Nontrivial M] :
    ∃ (π : K[X]) (w : M), π.Monic ∧ Irreducible π ∧ w ≠ 0 ∧ AdjoinRoot.mk χ π • w = 0 := by
  classical
  set f := Algebra.lsmul K K M (AdjoinRoot.root χ)
  have hint : IsIntegral K f := IsIntegral.of_finite K f
  have hμ0 : minpoly K f ≠ 0 := minpoly.ne_zero hint
  have hμu : ¬IsUnit (minpoly K f) :=
    Polynomial.not_isUnit_of_natDegree_pos _ (minpoly.natDegree_pos hint)
  obtain ⟨π, hπ⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hμ0 hμu
  have hπirr : Irreducible π := UniqueFactorizationMonoid.irreducible_of_normalized_factor π hπ
  have hπmon : π.Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor π hπ]
    exact Polynomial.monic_normalize hπirr.ne_zero
  obtain ⟨h, hh⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hπ
  have hμmon : (minpoly K f).Monic := minpoly.monic hint
  have hhmon : h.Monic := hπmon.of_mul_monic_left (hh ▸ hμmon)
  have hne : aeval f h ≠ 0 := by
    refine minpoly.aeval_ne_zero_of_dvdNotUnit_minpoly hint hhmon
      ⟨hhmon.ne_zero, π, hπirr.not_isUnit, ?_⟩
    rw [hh, mul_comm]
  obtain ⟨v, hv⟩ : ∃ v, aeval f h v ≠ 0 := by
    by_contra hcon
    exact hne (LinearMap.ext fun v => not_not.mp fun hv => hcon ⟨v, hv⟩)
  refine ⟨π, aeval f h v, hπmon, hπirr, hv, ?_⟩
  have h1 : aeval f (minpoly K f) v = 0 := by rw [minpoly.aeval]; rfl
  rw [hh, map_mul, Module.End.mul_apply] at h1
  rw [← improvementCharpoly_aeval_apply]
  exact h1

theorem improvementCharpoly_torsionOf_eq {M : Type*} [AddCommGroup M] [Module (AdjoinRoot χ) M]
    {π : K[X]} (hπ : Irreducible π) {w : M} (hw : w ≠ 0) (hπw : AdjoinRoot.mk χ π • w = 0) :
    (Ideal.torsionOf (AdjoinRoot χ) M w).comap (AdjoinRoot.mk χ) = Ideal.span {π} ∧
      Ideal.torsionOf (AdjoinRoot χ) M w = Ideal.span {AdjoinRoot.mk χ π} ∧ π ∣ χ := by
  set J := Ideal.torsionOf (AdjoinRoot χ) M w
  have hJ : J ≠ ⊤ := by
    intro h
    apply hw
    have h1 : (1 : AdjoinRoot χ) ∈ J := h ▸ Submodule.mem_top
    rw [Ideal.mem_torsionOf_iff, one_smul] at h1
    exact h1
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible hπ
  have hle : Ideal.span {π} ≤ J.comap (AdjoinRoot.mk χ) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hπw
  have hcomap : J.comap (AdjoinRoot.mk χ) = Ideal.span {π} :=
    (hmax.eq_of_le (Ideal.comap_ne_top _ hJ) hle).symm
  refine ⟨hcomap, ?_, ?_⟩
  · rw [← Ideal.map_comap_of_surjective (AdjoinRoot.mk χ) AdjoinRoot.mk_surjective J, hcomap,
      Ideal.map_span, Set.image_singleton]
  · have hχ : χ ∈ J.comap (AdjoinRoot.mk χ) := by
      rw [Ideal.mem_comap, AdjoinRoot.mk_self]
      exact J.zero_mem
    rw [hcomap] at hχ
    exact Ideal.mem_span_singleton.mp hχ

theorem improvementCharpoly_charpoly_span {M : Type*} [AddCommGroup M] [Module (AdjoinRoot χ) M]
    [Module K M] [IsScalarTower K (AdjoinRoot χ) M] {π : K[X]} (hπmon : π.Monic)
    (hπ : Irreducible π) {w : M} (hw : w ≠ 0) (hπw : AdjoinRoot.mk χ π • w = 0)
    [FiniteDimensional K (Submodule.span (AdjoinRoot χ) {w})] :
    (Algebra.lsmul K K (Submodule.span (AdjoinRoot χ) {w}) (AdjoinRoot.root χ)).charpoly = π := by
  obtain ⟨hcomap, -, hdvd⟩ := improvementCharpoly_torsionOf_eq hπ hw hπw
  set J := Ideal.torsionOf (AdjoinRoot χ) M w
  let L : AdjoinRoot χ →ₐ[K] AdjoinRoot π := AdjoinRoot.algHomOfDvd K χ π hdvd
  have hLroot : L (AdjoinRoot.root χ) = AdjoinRoot.root π :=
    AdjoinRoot.algHomOfDvd_root (R := K) χ π hdvd
  have : Module.Finite K (AdjoinRoot π) := (AdjoinRoot.powerBasis' hπmon).finite
  have hLmk : ∀ g : K[X], L (AdjoinRoot.mk χ g) = AdjoinRoot.mk π g := by
    intro g
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, hLroot, AdjoinRoot.aeval_eq]
  have hsurj : Function.Surjective L := by
    intro a
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    exact ⟨AdjoinRoot.mk χ g, hLmk g⟩
  have hker : J = RingHom.ker L := by
    ext q
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective q
    rw [RingHom.mem_ker, hLmk, AdjoinRoot.mk_eq_zero, ← Ideal.mem_comap, hcomap,
      Ideal.mem_span_singleton]
  let A : (AdjoinRoot χ ⧸ J) ≃ₐ[K] AdjoinRoot π :=
    (Ideal.quotientEquivAlgOfEq K hker).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  have hA : ∀ q, A (Submodule.Quotient.mk q) = L q := by
    intro q
    change A (Ideal.Quotient.mk J q) = L q
    simp only [A, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Ideal.quotientKerAlgEquivOfSurjective_mk]
  let e1 := Ideal.quotTorsionOfEquivSpanSingleton (AdjoinRoot χ) M w
  let E : Submodule.span (AdjoinRoot χ) {w} ≃ₗ[K] AdjoinRoot π :=
    (e1.symm.restrictScalars K).trans A.toLinearEquiv
  have hE : ∀ n, E (AdjoinRoot.root χ • n) = AdjoinRoot.root π * E n := by
    intro n
    change A (e1.symm (AdjoinRoot.root χ • n)) = AdjoinRoot.root π * A (e1.symm n)
    rw [LinearEquiv.map_smul]
    obtain ⟨q, hq⟩ := Submodule.mkQ_surjective J (e1.symm n)
    rw [← hq, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, hA, hA, smul_eq_mul, map_mul, hLroot]
  have hconj : E.conj (Algebra.lsmul K K (Submodule.span (AdjoinRoot χ) {w}) (AdjoinRoot.root χ)) =
      Algebra.lmul K (AdjoinRoot π) (AdjoinRoot.root π) := by
    ext a
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, Algebra.lsmul_apply, hE, LinearEquiv.apply_symm_apply]
    rfl
  rw [← LinearEquiv.charpoly_conj E, hconj, improvementCharpoly_charpoly_lmul_root hπmon]

theorem improvementCharpoly_finrank_span {M : Type*} [AddCommGroup M] [Module (AdjoinRoot χ) M]
    [Module K'' M] [IsScalarTower K'' (AdjoinRoot χ) M] {π : K[X]} (hπ : Irreducible π) {w : M}
    (hw : w ≠ 0) (hπw : AdjoinRoot.mk χ π • w = 0) :
    finrank K'' (Submodule.span (AdjoinRoot χ) {w}) =
      finrank K'' (AdjoinRoot χ ⧸ Ideal.span {AdjoinRoot.mk χ π}) := by
  obtain ⟨-, hJ, -⟩ := improvementCharpoly_torsionOf_eq hπ hw hπw
  rw [← ((Ideal.quotTorsionOfEquivSpanSingleton (AdjoinRoot χ) M w).restrictScalars
    K'').finrank_eq, hJ]

variable (K'' χ) in

def improvementCharpolyCount [DecidableEq K] (c : K[X]) : ℕ :=
  ((UniqueFactorizationMonoid.normalizedFactors c).map
    fun π => finrank K'' (AdjoinRoot χ ⧸ Ideal.span {AdjoinRoot.mk χ π})).sum

theorem improvementCharpolyCount_one [DecidableEq K] :
    improvementCharpolyCount K'' χ 1 = 0 := by
  simp [improvementCharpolyCount]

theorem improvementCharpolyCount_mul [DecidableEq K] {π c : K[X]} (hπmon : π.Monic)
    (hπ : Irreducible π) (hc : c ≠ 0) :
    improvementCharpolyCount K'' χ (π * c) =
      finrank K'' (AdjoinRoot χ ⧸ Ideal.span {AdjoinRoot.mk χ π}) +
        improvementCharpolyCount K'' χ c := by
  rw [improvementCharpolyCount, UniqueFactorizationMonoid.normalizedFactors_mul hπ.ne_zero hc,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hπ, hπmon.normalize_eq_self,
    Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    improvementCharpolyCount]

theorem improvementCharpoly_finrank_eq_count [DecidableEq K] [Module.Finite K'' (AdjoinRoot χ)]
    (n : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module (AdjoinRoot χ) M] [Module K M]
      [Module K'' M] [IsScalarTower K (AdjoinRoot χ) M] [IsScalarTower K'' (AdjoinRoot χ) M]
      [FiniteDimensional K M], finrank K M = n →
      finrank K'' M = improvementCharpolyCount K'' χ
        (Algebra.lsmul K K M (AdjoinRoot.root χ)).charpoly := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ _ _ _ hn
  rcases subsingleton_or_nontrivial M with hM | hM
  · have hc : (Algebra.lsmul K K M (AdjoinRoot.root χ)).charpoly = 1 := by
      apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
      rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton]
    rw [Module.finrank_zero_of_subsingleton, hc, improvementCharpolyCount_one]
  · obtain ⟨π, w, hπmon, hπ, hw, hπw⟩ := improvementCharpoly_exists_root (χ := χ) M
    set N := Submodule.span (AdjoinRoot χ) {w} with hN
    have : Module.Finite (AdjoinRoot χ) M := Module.Finite.of_restrictScalars_finite K _ M
    have : Module.Finite K'' M := Module.Finite.trans (AdjoinRoot χ) M
    have : FiniteDimensional K (M ⧸ N) :=
      Module.Finite.of_surjective ((N.mkQ).restrictScalars K) N.mkQ_surjective
    have : FiniteDimensional K N :=
      Module.Finite.of_injective ((N.subtype).restrictScalars K) Subtype.val_injective
    have hdimK : finrank K (M ⧸ N) + finrank K N = finrank K M :=
      (N.restrictScalars K).finrank_quotient_add_finrank
    have hdim'' : finrank K'' (M ⧸ N) + finrank K'' N = finrank K'' M :=
      (N.restrictScalars K'').finrank_quotient_add_finrank
    have : Nontrivial N := ⟨⟨⟨w, Submodule.mem_span_singleton_self w⟩, 0, fun h =>
      hw (congrArg Subtype.val h)⟩⟩
    have hNpos : 0 < finrank K N := Module.finrank_pos
    have hlt : finrank K (M ⧸ N) < n := by omega
    have hIH := ih _ hlt (M ⧸ N) rfl
    have hcN := improvementCharpoly_charpoly_span (K := K) hπmon hπ hw hπw
    have hrN := improvementCharpoly_finrank_span (K'' := K'') hπ hw hπw
    have hinv : N.restrictScalars K ≤
        (N.restrictScalars K).comap (Algebra.lsmul K K M (AdjoinRoot.root χ)) :=
      fun m hm => N.smul_mem (AdjoinRoot.root χ) hm
    have hmul : (Algebra.lsmul K K M (AdjoinRoot.root χ)).charpoly =
        (Algebra.lsmul K K N (AdjoinRoot.root χ)).charpoly *
          (Algebra.lsmul K K (M ⧸ N) (AdjoinRoot.root χ)).charpoly :=
      improvementCharpoly_charpoly_eq_mul (N.restrictScalars K) _ hinv
    rw [← hdim'', hIH, hrN, hmul, hcN,
      improvementCharpolyCount_mul hπmon hπ (LinearMap.charpoly_monic _).ne_zero, add_comm]

end Quotient

theorem improvementCharpoly_finrank_eq_of_charpoly_eq {K K'' : Type*} [Field K] [Field K'']
    {χ : Polynomial K} (_hχ : χ.Monic) [Algebra K'' (AdjoinRoot χ)]
    [Module.Finite K'' (AdjoinRoot χ)] (M M' : Type*) [AddCommGroup M] [AddCommGroup M']
    [Module (AdjoinRoot χ) M] [Module (AdjoinRoot χ) M'] [Module K M] [Module K M']
    [IsScalarTower K (AdjoinRoot χ) M] [IsScalarTower K (AdjoinRoot χ) M']
    [Module K'' M] [Module K'' M'] [IsScalarTower K'' (AdjoinRoot χ) M]
    [IsScalarTower K'' (AdjoinRoot χ) M'] [FiniteDimensional K M] [FiniteDimensional K M']
    (h : LinearMap.charpoly ((LinearMap.lsmul (AdjoinRoot χ) M (AdjoinRoot.root χ)).restrictScalars K) =
      LinearMap.charpoly ((LinearMap.lsmul (AdjoinRoot χ) M' (AdjoinRoot.root χ)).restrictScalars K)) :
    Module.finrank K'' M = Module.finrank K'' M' := by
  classical
  have e1 : (LinearMap.lsmul (AdjoinRoot χ) M (AdjoinRoot.root χ)).restrictScalars K =
      Algebra.lsmul K K M (AdjoinRoot.root χ) := LinearMap.ext fun _ => rfl
  have e2 : (LinearMap.lsmul (AdjoinRoot χ) M' (AdjoinRoot.root χ)).restrictScalars K =
      Algebra.lsmul K K M' (AdjoinRoot.root χ) := LinearMap.ext fun _ => rfl
  rw [e1, e2] at h
  rw [improvementCharpoly_finrank_eq_count (K := K) (K'' := K'') (χ := χ) _ M rfl,
    improvementCharpoly_finrank_eq_count (K := K) (K'' := K'') (χ := χ) _ M' rfl, h]

end LocalInvariant

end LargeCharacteristic

end
