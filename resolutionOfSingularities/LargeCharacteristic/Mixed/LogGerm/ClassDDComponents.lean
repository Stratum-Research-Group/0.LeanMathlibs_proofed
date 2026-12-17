import LargeCharacteristic.Mixed.LogGerm.MuDecomposition
import LargeCharacteristic.LocalInvariant.RingEquivTransport

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

variable {T : Type u} [CommRing T] [IsLocalRing T]

private theorem classDDComp_isField [IsReduced T] {P : Ideal T} [P.IsPrime]
    (hP : P ∈ minimalPrimes T) : IsField (Localization.AtPrime P) := by
  have : Ring.KrullDimLE 0 (Localization.AtPrime P) := .of_isLocalization P hP _
  exact Ring.KrullDimLE.isField_of_isReduced

private theorem classDDComp_length [IsReduced T] {P : Ideal T} [P.IsPrime]
    (hP : P ∈ minimalPrimes T) : muDecompLength P T = 1 := by
  have e : LocalizedModule P.primeCompl T ≃ₗ[Localization.AtPrime P] Localization.AtPrime P :=
    (LocalizedModule.equivTensorProduct P.primeCompl T).trans
      (TensorProduct.AlgebraTensorModule.rid T (Localization.AtPrime P) (Localization.AtPrime P))
  have hs : IsSimpleModule (Localization.AtPrime P) (Localization.AtPrime P) := by
    let := (classDDComp_isField hP).toField
    infer_instance
  unfold muDecompLength
  rw [e.length_eq, Module.length_eq_one_iff.mpr hs]
  rfl

private theorem classDDComp_comap_eq_bot_iff (hT : IsClassDD T) {n : ℕ}
    {χ : MvPowerSeries (Fin n) (ResidueField T) →+* T} (hχ : IsProjection T χ) (W : Ideal T) :
    (W.IsPrime ∧ W.comap χ = ⊥) ↔ W ∈ minimalPrimes T := by
  have := hT.isNoetherianRing
  obtain ⟨n₀, φ₀, hφ₀, htf₀⟩ := hT.exists_projection
  have htf := unmixed_isTorsionFreeVia hφ₀ htf₀ hχ
  have hmin : ∀ Q ∈ minimalPrimes T, Q.comap χ = ⊥ := by
    intro Q hQ
    rw [eq_bot_iff]
    intro v hv
    rw [Ideal.mem_comap] at hv
    refine (Ideal.mem_bot).2 ?_
    by_contra hv0
    apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hv hQ
    rw [mem_nonZeroDivisors_iff_right]
    intro d hd
    exact (htf v d (by rw [mul_comm]; exact hd)).resolve_left hv0
  constructor
  · rintro ⟨hWp, hW⟩
    obtain ⟨Q, hQ, hQW⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal T) ≤ W)
    have hQ' : Q ∈ minimalPrimes T := hQ
    have := hQ.1.1
    let := χ.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin n) (ResidueField T)) T := hχ.finite
    rcases eq_or_lt_of_le hQW with h | h
    · exact h ▸ hQ'
    · have hlt := Ideal.IsIntegral.under_lt_under (R := MvPowerSeries (Fin n) (ResidueField T)) h
      have e1 : Q.under (MvPowerSeries (Fin n) (ResidueField T)) = ⊥ := hmin Q hQ'
      have e2 : W.under (MvPowerSeries (Fin n) (ResidueField T)) = ⊥ := hW
      rw [e1, e2] at hlt
      exact absurd hlt (lt_irrefl _)
  · intro hW
    exact ⟨hW.1.1, hmin W hW⟩

private def classDDCompSeries {κ κ' : Type u} [Field κ] [Field κ'] (n : ℕ) (lk : κ' ≃+* κ) :
    MvPowerSeries (Fin n) κ' ≃+* MvPowerSeries (Fin n) κ :=
  RingEquiv.ofRingHom (MvPowerSeries.map (lk : κ' →+* κ)) (MvPowerSeries.map (lk.symm : κ →+* κ'))
    (by ext f μ; simp) (by ext f μ; simp)

private theorem classDDComp_rank_quot (hT : IsClassDD T) {n : ℕ}
    {χ : MvPowerSeries (Fin n) (ResidueField T) →+* T} (hχ : IsReductionProjection T χ)
    (P : Ideal T) [P.IsPrime] (hP : P.comap χ = ⊥) :
    letI := χ.toAlgebra
    haveI := muDecomp_quot_isLocalRing T P
    genericRank (MvPowerSeries (Fin n) (ResidueField T)) (T ⧸ P) = ClassDD.mu (T ⧸ P) := by
  let := χ.toAlgebra
  have := muDecomp_quot_isLocalRing T P
  have := hT.isNoetherianRing
  have := hT.isAdicComplete
  have : Infinite (ResidueField T) := hT.infinite_residueField
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField T)) T := hχ.isProjection.finite
  have hmax : (maximalIdeal T).map (Ideal.Quotient.mk P) = maximalIdeal (T ⧸ P) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  let f0 : ResidueField T →+* ResidueField (T ⧸ P) :=
    (residue (T ⧸ P)).comp ((Ideal.Quotient.mk P).comp (χ.comp MvPowerSeries.C))
  have hf0 : Function.Bijective f0 := by
    refine ⟨f0.injective, fun a' => ?_⟩
    obtain ⟨z, rfl⟩ := residue_surjective a'
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨residue T d, ?_⟩
    have h1 : χ (MvPowerSeries.C (residue T d)) - d ∈ maximalIdeal T := by
      rw [← residue_eq_zero_iff, map_sub, hχ.isProjection.residue_apply_C, sub_self]
    have h2 : Ideal.Quotient.mk P (χ (MvPowerSeries.C (residue T d)) - d) ∈
        maximalIdeal (T ⧸ P) := by
      rw [← hmax]
      exact Ideal.mem_map_of_mem _ h1
    rw [map_sub, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at h2
    exact h2
  let lk : ResidueField (T ⧸ P) ≃+* ResidueField T := (RingEquiv.ofBijective f0 hf0).symm
  let θ := classDDCompSeries n lk
  have hθC : ∀ c, θ (MvPowerSeries.C c) = MvPowerSeries.C (lk c) := fun c => by
    simp [θ, classDDCompSeries, MvPowerSeries.map_C]
  have hθX : ∀ i, θ (MvPowerSeries.X i) = MvPowerSeries.X i := fun i => by
    simp [θ, classDDCompSeries, MvPowerSeries.map_X]
  let ψ : MvPowerSeries (Fin n) (ResidueField (T ⧸ P)) →+* T ⧸ P :=
    (Ideal.Quotient.mk P).comp (χ.comp (θ : MvPowerSeries (Fin n) (ResidueField (T ⧸ P)) →+*
      MvPowerSeries (Fin n) (ResidueField T)))
  have hψ : ∀ v, ψ v = Ideal.Quotient.mk P (χ (θ v)) := fun _ => rfl
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hψ, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hP, Ideal.mem_bot] at hv
    exact θ.injective (hv.trans (map_zero θ).symm)
  have hproj : IsProjection (T ⧸ P) ψ :=
    { injective := hinj
      isLocalHom := ⟨fun v hv => by
        have h1 : IsUnit (χ (θ v)) := by
          by_contra hne
          have hm : χ (θ v) ∈ maximalIdeal T := (mem_maximalIdeal _).2 hne
          have hm' : Ideal.Quotient.mk P (χ (θ v)) ∈ maximalIdeal (T ⧸ P) := by
            rw [← hmax]
            exact Ideal.mem_map_of_mem _ hm
          exact (mem_maximalIdeal _).1 hm' hv
        have := hχ.isProjection.isLocalHom
        exact (isUnit_map_iff θ v).1 (isUnit_of_map_unit χ _ h1)⟩
      residue_apply_C := fun c => by
        rw [hψ, hθC]
        exact (RingEquiv.ofBijective f0 hf0).apply_symm_apply c
      finite := by
        have h1 : (θ : MvPowerSeries (Fin n) (ResidueField (T ⧸ P)) →+*
            MvPowerSeries (Fin n) (ResidueField T)).Finite :=
          RingHom.Finite.of_surjective _ θ.surjective
        exact (RingHom.Finite.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective).comp
          (hχ.isProjection.finite.comp h1) }
  have hred : IsReductionProjection (T ⧸ P) ψ := by
    refine ⟨hproj, ?_⟩
    obtain ⟨N, hN⟩ := hχ.exists_reduction
    refine ⟨N, ?_⟩
    have hid : projectionIdeal (T ⧸ P) ψ = (projectionIdeal T χ).map (Ideal.Quotient.mk P) := by
      simp only [projectionIdeal, Ideal.map_span]
      congr 1
      ext y
      simp [hψ, hθX]
    rw [hid, ← hmax, ← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.map_mul, hN]
  have hDD : IsClassDD (T ⧸ P) :=
    { isNoetherianRing := Ideal.Quotient.isNoetherianRing _
      isAdicComplete := sepFinite_quotient_isAdicComplete P (Ideal.IsPrime.ne_top inferInstance)
      infinite_residueField := Infinite.of_injective lk.symm lk.symm.injective
      exists_projection := ⟨n, ψ, hproj, fun v d h => by
        rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (hinj (h.trans (map_zero ψ).symm))
        · exact Or.inr h⟩ }
  rw [← ClassDD.projectionRank_eq_mu hDD hred]
  let : Algebra (MvPowerSeries (Fin n) (ResidueField T))
      (MvPowerSeries (Fin n) (ResidueField (T ⧸ P))) :=
    (θ.symm : MvPowerSeries (Fin n) (ResidueField T) →+*
      MvPowerSeries (Fin n) (ResidueField (T ⧸ P))).toAlgebra
  let : Algebra (MvPowerSeries (Fin n) (ResidueField (T ⧸ P))) (T ⧸ P) := ψ.toAlgebra
  have : IsScalarTower (MvPowerSeries (Fin n) (ResidueField T))
      (MvPowerSeries (Fin n) (ResidueField (T ⧸ P))) (T ⧸ P) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show Ideal.Quotient.mk P (χ x) = ψ (θ.symm x)
      rw [hψ, RingEquiv.apply_symm_apply]
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField T)) (T ⧸ P) :=
    Module.Finite.trans T (T ⧸ P)
  exact (ClassDDTransport.genericRank_eq_of_bijective (R := MvPowerSeries (Fin n) (ResidueField T))
    (R' := MvPowerSeries (Fin n) (ResidueField (T ⧸ P))) (E := T ⧸ P) (E' := T ⧸ P)
    θ.symm.bijective AlgEquiv.refl).symm

theorem classDDComp_mu_eq_sum {T : Type u} [CommRing T] [IsLocalRing T] [IsReduced T]
    (hT : IsClassDD T) (hfin : (minimalPrimes T).Finite) :
    ClassDD.mu T = ∑ P : hfin.toFinset,
      (haveI := Ideal.minimalPrimes_isPrime ((Set.Finite.mem_toFinset hfin).mp P.2)
       haveI := muDecomp_quot_isLocalRing T P.1
       ClassDD.mu (T ⧸ P.1)) := by
  classical
  obtain ⟨n, χ, hχ, hrank⟩ := ClassDD.exists_isReductionProjection hT
  let : Algebra (MvPowerSeries (Fin n) (ResidueField T)) T := χ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField T)) T := hχ.isProjection.finite
  have := hT.isNoetherianRing
  have hsum := muDecomp_genericRank_eq_finsum (V := MvPowerSeries (Fin n) (ResidueField T))
    (D' := T) (M := T)
  have hμ : genericRank (MvPowerSeries (Fin n) (ResidueField T)) T = ClassDD.mu T := hrank
  rw [hμ] at hsum
  let g : Ideal T → ℤ := fun W => if h : W ∈ minimalPrimes T then
    (haveI := h.1.1; haveI := muDecomp_quot_isLocalRing T W; (ClassDD.mu (T ⧸ W) : ℤ)) else 0
  have hterm : ∀ W : Ideal T,
      (∑ᶠ (hW : W.IsPrime ∧
          W.comap (algebraMap (MvPowerSeries (Fin n) (ResidueField T)) T) = ⊥),
        (haveI := hW.1; muDecompLength W T) *
          (genericRank (MvPowerSeries (Fin n) (ResidueField T)) (T ⧸ W) : ℤ)) = g W := by
    intro W
    rw [finsum_eq_dif]
    have hiff : (W.IsPrime ∧
        W.comap (algebraMap (MvPowerSeries (Fin n) (ResidueField T)) T) = ⊥) ↔
        W ∈ minimalPrimes T :=
      classDDComp_comap_eq_bot_iff hT hχ.isProjection W
    by_cases hW : W ∈ minimalPrimes T
    · rw [dif_pos (hiff.2 hW)]
      simp only [g, dif_pos hW]
      have := hW.1.1
      have := muDecomp_quot_isLocalRing T W
      have h1 : muDecompLength W T = 1 := classDDComp_length hW
      have h2 : genericRank (MvPowerSeries (Fin n) (ResidueField T)) (T ⧸ W) =
          ClassDD.mu (T ⧸ W) := classDDComp_rank_quot hT hχ W (hiff.2 hW).2
      simp only [h1, h2, one_mul]
    · rw [dif_neg (fun h => hW (hiff.1 h))]
      simp only [g, dif_neg hW]
  have hsum' : (ClassDD.mu T : ℤ) = ∑ᶠ W, g W := hsum.trans (finsum_congr hterm)
  have hsupp : Function.support g ⊆ ↑hfin.toFinset := by
    intro W hW
    rw [Function.mem_support] at hW
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra h
    exact hW (dif_neg h)
  rw [finsum_eq_sum_of_support_subset g hsupp, ← Finset.sum_coe_sort] at hsum'
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, hsum']
  refine Finset.sum_congr rfl fun P _ => ?_
  exact dif_pos ((Set.Finite.mem_toFinset hfin).mp P.2)

end LargeCharacteristic.Mixed
