import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.DilatationConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open KaehlerDifferential TensorProduct

theorem exists_smul_mem_of_resField_tmul_eq_zero {A M : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] (q : Ideal A) [q.IsPrime] (m : M) (h : (1 : q.ResidueField) ⊗ₜ[A] m = 0) :
    ∃ b ∉ q, b • m ∈ q • (⊤ : Submodule A M) := by
  classical
  let T := (A ⧸ q) ⊗[A] M
  have h1 : (1 : q.ResidueField) ⊗ₜ[A ⧸ q] ((1 : A ⧸ q) ⊗ₜ[A] m) = 0 := by
    rw [← (TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ q) q.ResidueField
      q.ResidueField M).map_eq_zero_iff, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      one_smul]
    exact h
  have hloc : IsLocalizedModule (nonZeroDivisors (A ⧸ q))
      (TensorProduct.mk (A ⧸ q) q.ResidueField T 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors (A ⧸ q)) q.ResidueField _).mpr
      (TensorProduct.isBaseChange _ _ _)
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (A ⧸ q))
    (TensorProduct.mk (A ⧸ q) q.ResidueField T 1)).mp h1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (c : A ⧸ q)
  refine ⟨b, ?_, ?_⟩
  · intro hbq
    apply nonZeroDivisors.coe_ne_zero c
    rw [← hb]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hbq
  · have h2 : (Ideal.Quotient.mk q b) ⊗ₜ[A] m = (0 : T) := by
      rw [hb, ← hc, Submonoid.smul_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h3 := congrArg (TensorProduct.quotTensorEquivQuotSMul M q) h2
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, map_zero] at h3
    exact (Submodule.Quotient.mk_eq_zero _).mp h3

theorem exists_conormal_retraction (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (t : R)
    (W : Ideal A) (n : ℕ) (hW : Ideal.span {t ^ n} ≤ W.comap (algebraMap R A))
    (hC : letI := Ideal.Quotient.algebraQuotientOfLEComap hW
      Algebra.FormallySmooth (R ⧸ Ideal.span {t ^ n}) (A ⧸ W)) :
    ∃ ρ : Ω[A⁄R] →ₗ[A] (A ⧸ (W ^ 2 ⊔ Ideal.span {algebraMap R A t ^ n})),
      (∀ v, ρ v ∈ W.map (Ideal.Quotient.mk _)) ∧
      ∀ w ∈ W, ρ (D R A w) = - Ideal.Quotient.mk _ w := by
  classical
  set J : Ideal A := W ^ 2 ⊔ Ideal.span {algebraMap R A t ^ n} with hJdef
  have hJW : J ≤ W := by
    refine sup_le (Ideal.pow_le_self two_ne_zero) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, ← map_pow]
    exact hW (Ideal.mem_span_singleton_self _)
  have hJ : Ideal.span {t ^ n} ≤ J.comap (algebraMap R A) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  letI := Ideal.Quotient.algebraQuotientOfLEComap hW
  letI := Ideal.Quotient.algebraQuotientOfLEComap hJ
  let g : (A ⧸ J) →ₐ[R ⧸ Ideal.span {t ^ n}] (A ⧸ W) :=
    { Ideal.Quotient.factor hJW with
      commutes' := by
        intro r
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        rfl }
  have hgmk : ∀ a : A, g (Ideal.Quotient.mk J a) = Ideal.Quotient.mk W a := fun _ => rfl
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk J a, hgmk a⟩
  set I : Ideal (A ⧸ J) := RingHom.ker (g : A ⧸ J →+* A ⧸ W) with hIdef
  have hIW : I ≤ W.map (Ideal.Quotient.mk J) := by
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : Ideal.Quotient.mk W a = 0 := by
      rw [← hgmk]; exact hy
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  have hI : I ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro y hy z hz
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hIW hy)
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hIW hz)
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (by rw [pow_two]; exact Ideal.mul_mem_mul ha hb)
  have hnil : IsNilpotent (RingHom.ker (g : A ⧸ J →+* A ⧸ W)) := ⟨2, by rw [Ideal.zero_eq_bot]; exact hI⟩
  let ψ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id _ (A ⧸ W)) g hg hnil
  have hψ : ∀ y, g (ψ y) = y := fun y =>
    DFunLike.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id _ (A ⧸ W)) g hg hnil) y
  let f : A →ₐ[R] A ⧸ J :=
    { toRingHom := (ψ : A ⧸ W →+* A ⧸ J).comp (Ideal.Quotient.mk W)
      commutes' := by
        intro r
        exact ψ.commutes (Ideal.Quotient.mk _ r) }
  have hf : ∀ a, f a = ψ (Ideal.Quotient.mk W a) := fun _ => rfl
  have he : (Ideal.Quotient.mkₐ R I).comp f = IsScalarTower.toAlgHom R A ((A ⧸ J) ⧸ I) := by
    ext a
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom']
    rw [IsScalarTower.algebraMap_apply A (A ⧸ J) ((A ⧸ J) ⧸ I), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
    show g (f a - Ideal.Quotient.mk J a) = 0
    rw [map_sub, hf, hψ, hgmk, sub_self]
  let Dv := derivationToSquareZeroOfLift I hI f he
  refine ⟨(I.subtype.restrictScalars A).comp Dv.liftKaehlerDifferential, fun v => ?_, fun w hw => ?_⟩
  · exact hIW (Dv.liftKaehlerDifferential v).2
  · rw [LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
    change ((Dv w : I) : A ⧸ J) = _
    rw [derivationToSquareZeroOfLift_apply, hf, Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero,
      zero_sub, Ideal.Quotient.algebraMap_eq]

set_option maxHeartbeats 800000 in
theorem adaptedCoordinatesAtPoint : ExistsAdaptedCoordinatesAtPoint.{u} := by
  unfold ExistsAdaptedCoordinatesAtPoint
  intro R A _ _ _ t W n hW hA hC q _ hWq
  classical
  let g : A → q.ResidueField ⊗[A] Ω[A⁄R] := fun a => (1 : q.ResidueField) ⊗ₜ[A] KaehlerDifferential.D R A a
  obtain ⟨T1, hT1W, -, hWspan, hT1⟩ := exists_linearIndepOn_extension (K := q.ResidueField) (v := g)
    (s := ∅) (t := (W : Set A)) (linearIndepOn_empty q.ResidueField g) (Set.empty_subset _)
  obtain ⟨T, -, hT1T, hspan, hT⟩ := exists_linearIndepOn_extension (K := q.ResidueField) (v := g)
    hT1 (Set.subset_univ T1)
  haveI : Finite T := LinearIndependent.finite hT
  haveI : Finite T1 := Set.Finite.to_subtype ((Set.toFinite T).subset hT1T)
  haveI : Finite ↑(T \ T1) := Set.Finite.to_subtype ((Set.toFinite T).subset Set.sdiff_subset)
  let e1 := (Finite.equivFin T1).symm
  let e2 := (Finite.equivFin ↑(T \ T1)).symm
  let s := Nat.card T1
  let m := Nat.card ↑(T \ T1)
  let E : Fin (s + m) ≃ T :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumDiffSubset hT1T))
  let x : Fin (s + m) → A := fun i => (E i : A)
  have hx1 : ∀ i : Fin s, x (Fin.castAdd m i) = (e1 i : A) := by
    intro i
    show ((Equiv.Set.sumDiffSubset hT1T) ((Equiv.sumCongr e1 e2) (finSumFinEquiv.symm (Fin.castAdd m i))) : A) = _
    rw [finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.sumDiffSubset_apply_inl]
  have htop : Submodule.span q.ResidueField (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    induction v using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul k ω =>
      have hω : (1 : q.ResidueField) ⊗ₜ[A] ω ∈ Submodule.span q.ResidueField (Set.range g) := by
        have hωs : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        induction hωs using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a, rfl⟩ := hy
          exact Submodule.subset_span ⟨a, rfl⟩
        | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
        | add y z _ _ hy hz => rw [TensorProduct.tmul_add]; exact add_mem hy hz
        | smul a y _ hy =>
          rw [TensorProduct.tmul_smul, ← algebraMap_smul q.ResidueField a]
          exact Submodule.smul_mem _ _ hy
      have hk : k ⊗ₜ[A] ω = k • ((1 : q.ResidueField) ⊗ₜ[A] ω) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hk]
      exact Submodule.smul_mem _ _ hω
    | add v v' hv hv' => exact add_mem hv hv'
  have hCfs : letI := Ideal.Quotient.algebraQuotientOfLEComap hW
      Algebra.FormallySmooth (R ⧸ Ideal.span {t ^ n}) (A ⧸ W) := by
    letI := Ideal.Quotient.algebraQuotientOfLEComap hW
    exact inferInstance
  obtain ⟨ρ, hρW, hρD⟩ := exists_conormal_retraction R A t W n hW hCfs
  refine ⟨s + m, s, x, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i = Fin.castAdd m ⟨i, hi⟩ := Fin.ext rfl
    rw [hi', hx1]
    exact hT1W (e1 _).2
  · exact hT.comp E E.injective
  · rw [eq_top_iff, ← htop, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha : g a ∈ Submodule.span q.ResidueField (g '' T) := hspan ⟨a, Set.mem_univ a, rfl⟩
    refine Submodule.span_mono ?_ ha
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨E.symm ⟨b, hb⟩, by simp [x, g]⟩
  · intro w hw
    have hgw : g w ∈ Submodule.span q.ResidueField (Set.range fun i : Fin s => g (e1 i)) := by
      have h0 := hWspan ⟨w, hw, rfl⟩
      refine Submodule.span_mono ?_ h0
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨e1.symm ⟨a, ha⟩, by simp only [Equiv.apply_symm_apply]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun q.ResidueField).mp hgw
    obtain ⟨b0, hb0⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (A ⧸ q)) (S := q.ResidueField) c
    have hb0' : ∀ i, ∃ y, algebraMap (A ⧸ q) q.ResidueField y = (b0 : A ⧸ q) • c i :=
      fun i => RingHom.mem_rangeS.mp (hb0 i)
    choose α hα using hb0'
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (b0 : A ⧸ q)
    choose a ha using fun i => Ideal.Quotient.mk_surjective (α i)
    have huq : u ∉ q := by
      intro h
      apply nonZeroDivisors.coe_ne_zero b0
      rw [← hu]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    set mm : Ω[A⁄R] := u • KaehlerDifferential.D R A w -
      ∑ i, a i • KaehlerDifferential.D R A (e1 i : A) with hmmdef
    have hmm : (1 : q.ResidueField) ⊗ₜ[A] mm = 0 := by
      rw [hmmdef, TensorProduct.tmul_sub, TensorProduct.tmul_sum, sub_eq_zero]
      simp only [TensorProduct.tmul_smul]
      change u • g w = ∑ i, a i • g (e1 i)
      have hL : u • g w = algebraMap (A ⧸ q) q.ResidueField (b0 : A ⧸ q) • g w := by
        rw [← algebraMap_smul q.ResidueField u, IsScalarTower.algebraMap_apply A (A ⧸ q) q.ResidueField,
          Ideal.Quotient.algebraMap_eq, hu]
      have hR : ∀ i, a i • g (e1 i) =
          (algebraMap (A ⧸ q) q.ResidueField (b0 : A ⧸ q) * c i) • g (e1 i) := by
        intro i
        rw [← algebraMap_smul q.ResidueField (a i), IsScalarTower.algebraMap_apply A (A ⧸ q) q.ResidueField,
          Ideal.Quotient.algebraMap_eq, ha i, hα i, Algebra.smul_def]
      rw [hL, Finset.sum_congr rfl (fun i _ => hR i)]
      simp only [mul_smul]
      rw [← Finset.smul_sum, hc]
    obtain ⟨β, hβq, hβ⟩ := exists_smul_mem_of_resField_tmul_eq_zero q mm hmm
    have hmem : ρ (β • mm) ∈ Ideal.map (Ideal.Quotient.mk (W ^ 2 ⊔ Ideal.span {algebraMap R A t ^ n})) (q * W) := by
      have h1 : ρ (β • mm) ∈ Submodule.map ρ (q • (⊤ : Submodule A Ω[A⁄R])) :=
        Submodule.mem_map_of_mem hβ
      rw [Submodule.map_smul''] at h1
      refine Submodule.smul_induction_on h1 ?_ ?_
      · intro r hr y hy
        obtain ⟨v, -, rfl⟩ := hy
        obtain ⟨w', hw', hw'eq⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hρW v)
        rw [← hw'eq, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
        exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul hr hw')
      · intro y z hy hz
        exact add_mem hy hz
    have hρe : ∀ i, ρ (KaehlerDifferential.D R A (e1 i : A)) = - Ideal.Quotient.mk (W ^ 2 ⊔ Ideal.span {algebraMap R A t ^ n}) (e1 i : A) :=
      fun i => hρD _ (hT1W (e1 i).2)
    have hcomp : ρ (β • mm) =
        Ideal.Quotient.mk (W ^ 2 ⊔ Ideal.span {algebraMap R A t ^ n}) (β * (∑ i, a i * (e1 i : A) - u * w)) := by
      rw [hmmdef, map_smul, map_sub, map_smul, hρD w hw, map_sum]
      simp only [map_smul, hρe, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul, map_sub,
        map_sum, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hcomp] at hmem
    obtain ⟨z, hz, hzeq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
    have hEz : β * (∑ i, a i * (e1 i : A) - u * w) - z ∈ (W ^ 2 ⊔ Ideal.span {algebraMap R A t ^ n}) := Ideal.Quotient.eq.mp hzeq.symm
    refine ⟨β * u, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hβq huq, ?_⟩
    have hJT : (W ^ 2 ⊔ Ideal.span {algebraMap R A t ^ n}) ≤ Ideal.span (x '' {i | ↑i < s}) ⊔ Ideal.span {algebraMap R A t ^ n} ⊔ q * W := by
      refine sup_le (le_trans ?_ le_sup_right) (le_sup_right.trans le_sup_left)
      rw [pow_two]
      exact Ideal.mul_mono_left hWq
    have hsum : β * ∑ i, a i * (e1 i : A) ∈ Ideal.span (x '' {i | ↑i < s}) := by
      refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_)
      exact Ideal.subset_span ⟨Fin.castAdd m i, by simp, hx1 i⟩
    have heq : β * u * w = β * ∑ i, a i * (e1 i : A) -
        (β * (∑ i, a i * (e1 i : A) - u * w) - z) - z := by ring
    rw [heq]
    exact sub_mem (sub_mem ((le_sup_left.trans le_sup_left : Ideal.span (x '' {i | ↑i < s}) ≤ _) hsum)
      (hJT hEz)) ((le_sup_right : q * W ≤ _) hz)

end Desingularization.FunctorialResolution.FormalTubes
