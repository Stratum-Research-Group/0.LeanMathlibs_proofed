import LargeCharacteristic.LocalInvariant.ImprovementWeierstrass

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped TensorProduct

namespace LocalInvariant

universe u

private theorem improvementRank_dvd_algebraMap {W B : Type*} [CommRing W] [IsDomain W]
    [CommRing B] [Algebra W B] [Module.Finite W B] {b : B} (hb : b ∈ nonZeroDivisors B) :
    ∃ t : W, t ≠ 0 ∧ ∃ b' : B, b * b' = algebraMap W B t := by
  classical
  obtain ⟨F, hFm, hF⟩ := Algebra.IsIntegral.isIntegral (R := W) b
  obtain ⟨q, hq, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hFm.ne_zero 0
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h
    apply hndvd
    rw [map_zero, sub_zero]
    exact Polynomial.X_dvd_iff.mpr h
  have hqb : Polynomial.aeval b q = 0 := by
    have h1 : Polynomial.aeval b F = 0 := hF
    rw [hq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero,
      sub_zero] at h1
    have hbk : b ^ F.rootMultiplicity 0 ∈ nonZeroDivisors B := pow_mem hb _
    exact (mem_nonZeroDivisors_iff.mp hbk).1 _ h1
  refine ⟨q.coeff 0, hq0, -(Polynomial.aeval b q.divX), ?_⟩
  have h2 := congrArg (Polynomial.aeval b) (Polynomial.X_mul_divX_add q)
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqb] at h2
  linear_combination -h2

private theorem improvementRank_isUnit_end {W L N : Type*} [CommRing W] [IsDomain W] [Field L]
    [Algebra W L] [IsFractionRing W L] [AddCommGroup N] [Module L N] [Module W N]
    [IsScalarTower W L N] (w : nonZeroDivisors W) :
    IsUnit (algebraMap W (Module.End W N) w) := by
  have hw : algebraMap W L w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors w.2
  rw [Module.End.isUnit_iff]
  constructor
  · intro a b hab
    simp only [Module.algebraMap_end_apply] at hab
    rw [← algebraMap_smul L (w : W) a, ← algebraMap_smul L (w : W) b] at hab
    exact smul_right_injective N hw hab
  · intro a
    refine ⟨(algebraMap W L w)⁻¹ • a, ?_⟩
    simp only [Module.algebraMap_end_apply]
    rw [← algebraMap_smul L (w : W), smul_smul, mul_inv_cancel₀ hw, one_smul]

private theorem improvementRank_abstract {V W D : Type u} [CommRing V] [IsDomain V] [CommRing W]
    [IsDomain W] [CommRing D] [Algebra V D] [Module.Finite V D] (ψ : W →+* D) (x : D)
    (P : Polynomial V) (hPm : P.Monic) (hPx : P.eval₂ (algebraMap V D) x = 0)
    (htf : ∀ v e, algebraMap V D v * e = 0 → v = 0 ∨ e = 0)
    (hχ : P.map (algebraMap V (FractionRing V)) = genericCharpoly V D x)
    (f : Polynomial W) (hfm : f.Monic) {d : ℕ} (hfd : f.natDegree ≤ d)
    (Ξ : AdjoinRoot P ≃+* AdjoinRoot f)
    (hβ : (AdjoinRoot.lift (algebraMap V D) x hPx).comp (Ξ.symm.toRingHom.comp (AdjoinRoot.of f)) = ψ) :
    letI := ψ.toModule; Module.finrank W D ≤ d := by
  classical
  let β : W →+* AdjoinRoot P := Ξ.symm.toRingHom.comp (AdjoinRoot.of f)
  let _ : Algebra W (AdjoinRoot P) := β.toAlgebra
  let Λ : AdjoinRoot f ≃ₗ[W] AdjoinRoot P :=
    { Ξ.symm with
      map_smul' := fun w b => by
        show Ξ.symm (w • b) = w • Ξ.symm b
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
        rfl }
  have hBfin : Module.Finite W (AdjoinRoot P) :=
    have : Module.Finite W (AdjoinRoot f) := (AdjoinRoot.powerBasis' hfm).finite
    Module.Finite.equiv Λ
  have hBfree : Module.Free W (AdjoinRoot P) :=
    have : Module.Free W (AdjoinRoot f) := Module.Free.of_basis (AdjoinRoot.powerBasis' hfm).basis
    Module.Free.of_equiv Λ
  have hBrank : Module.finrank W (AdjoinRoot P) ≤ d := by
    rw [← Λ.finrank_eq, (AdjoinRoot.powerBasis' hfm).finrank]
    exact hfd
  let _ : Module W D := ψ.toModule
  set K := FractionRing V
  set L := FractionRing W
  set χ : Polynomial K := P.map (algebraMap V K) with hχdef
  have hχm : χ.Monic := hPm.map _
  let θ : AdjoinRoot P →+* D := AdjoinRoot.lift (algebraMap V D) x hPx
  have hPr : P.eval₂ ((AdjoinRoot.of χ).comp (algebraMap V K)) (AdjoinRoot.root χ) = 0 := by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root]
  let ι : AdjoinRoot P →+* AdjoinRoot χ :=
    AdjoinRoot.lift ((AdjoinRoot.of χ).comp (algebraMap V K)) (AdjoinRoot.root χ) hPr
  have hιof : ∀ v : V, ι (AdjoinRoot.of P v) = AdjoinRoot.of χ (algebraMap V K v) := fun v =>
    AdjoinRoot.lift_of _
  have hmk : ∀ r : Polynomial K, AdjoinRoot.mk χ r = r.eval₂ (AdjoinRoot.of χ) (AdjoinRoot.root χ) :=
    fun r => by rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  have hιmk : ∀ p : Polynomial V, ι (AdjoinRoot.mk P p) = AdjoinRoot.mk χ (p.map (algebraMap V K)) :=
    fun p => by rw [AdjoinRoot.lift_mk, hmk, Polynomial.eval₂_map]
  have : Module.Finite K (AdjoinRoot χ) := (AdjoinRoot.powerBasis' hχm).finite
  have : Module.Free V (AdjoinRoot P) := Module.Free.of_basis (AdjoinRoot.powerBasis' hPm).basis
  have := hBfin
  have := hBfree
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
    have hr : AdjoinRoot.mk P p = AdjoinRoot.mk P (p %ₘ P) := by
      rw [AdjoinRoot.mk_eq_mk, Polynomial.modByMonic_eq_sub_mul_div p P]
      exact ⟨p /ₘ P, by ring⟩
    rw [hr] at hb ⊢
    rw [hιmk, AdjoinRoot.mk_eq_zero] at hb
    have hdeg : ((p %ₘ P).map (algebraMap V K)).degree < (P.map (algebraMap V K)).degree := by
      rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective V K),
        Polynomial.degree_map_eq_of_injective (IsFractionRing.injective V K)]
      exact Polynomial.degree_modByMonic_lt p hPm
    have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt hb hdeg
    rw [Polynomial.map_eq_zero_iff (IsFractionRing.injective V K)] at h0
    rw [h0, map_zero]
  have hfrac : ∀ q : AdjoinRoot χ, ∃ s : V, s ≠ 0 ∧ ∃ b : AdjoinRoot P,
      ι (AdjoinRoot.of P s) * q = ι b := by
    intro q
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective q
    obtain ⟨s, hs, hsr⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors V) r
    refine ⟨s, nonZeroDivisors.ne_zero hs,
      AdjoinRoot.mk P (IsLocalization.integerNormalization (nonZeroDivisors V) r), ?_⟩
    rw [hιmk, hsr, hιof, Algebra.smul_def, Polynomial.algebraMap_apply, map_mul, AdjoinRoot.mk_C]
  have : IsArtinianRing (AdjoinRoot χ) := IsArtinianRing.of_finite K (AdjoinRoot χ)
  have hunitV : ∀ s : V, s ≠ 0 → IsUnit (ι (AdjoinRoot.of P s)) := fun s hs => by
    rw [hιof]
    exact (IsUnit.mk0 _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hs)).map _
  have hBtf : ∀ (w : W) (b : AdjoinRoot P), w ≠ 0 → β w * b = 0 → b = 0 := fun w b hw h => by
    have h1 : w • b = 0 := by rw [Algebra.smul_def]; exact h
    exact (smul_eq_zero.mp h1).resolve_left hw
  have hω : ∀ w : nonZeroDivisors W, IsUnit ((ι.comp β) w) := by
    rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
    apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩ <;>
    · obtain ⟨s, hs, b, hb⟩ := hfrac q
      have h1 : ι (β w * b) = 0 := by
        rw [map_mul, ← hb]
        simp only [RingHom.comp_apply] at hq
        linear_combination (ι (AdjoinRoot.of P s)) * hq
      have hb0 := hBtf w b hw0 (hιinj (h1.trans (map_zero ι).symm))
      rw [hb0, map_zero] at hb
      exact (hunitV s hs).mul_right_eq_zero.mp hb
  let lq : L →+* AdjoinRoot χ := IsLocalization.lift (M := nonZeroDivisors W) (S := L) hω
  let _ : Algebra L (AdjoinRoot χ) := lq.toAlgebra
  have hlq : ∀ w : W, lq (algebraMap W L w) = ι (β w) := fun w => IsLocalization.lift_eq hω w
  let M := K ⊗[V] D
  let T : Module.End K M := Algebra.lmul K M (1 ⊗ₜ x)
  have hT : Polynomial.aeval T χ = 0 := by
    have h1 : χ = T.charpoly := hχ
    rw [h1]
    exact LinearMap.aeval_self_charpoly T
  let ρ : AdjoinRoot χ →ₐ[K] Module.End K M :=
    Ideal.Quotient.liftₐ (Ideal.span {χ}) (Polynomial.aeval T) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hT, mul_zero])
  have hρroot : ρ (AdjoinRoot.root χ) = T := by
    show Polynomial.aeval T Polynomial.X = T
    exact Polynomial.aeval_X T
  let _ : Module (AdjoinRoot χ) M := Module.compHom M ρ.toRingHom
  have hsmulQ : ∀ (q : AdjoinRoot χ) (m : M), q • m = ρ q m := fun _ _ => rfl
  have : IsScalarTower K (AdjoinRoot χ) M := ⟨fun k q m => by
    rw [hsmulQ, hsmulQ, map_smul]
    rfl⟩
  let _ : Module L M := Module.compHom M (algebraMap L (AdjoinRoot χ))
  have hsmulL : ∀ (l : L) (m : M), l • m = ρ (lq l) m := fun _ _ => rfl
  have : IsScalarTower L (AdjoinRoot χ) M := ⟨fun l q m => by
    rw [hsmulQ, hsmulQ, hsmulL, Algebra.smul_def, map_mul]
    rfl⟩
  let _ : Module W M := Module.compHom M (algebraMap W L)
  have : IsScalarTower W L M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : Module W (AdjoinRoot χ) := Module.compHom (AdjoinRoot χ) (algebraMap W L)
  have : IsScalarTower W L (AdjoinRoot χ) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hρof : ∀ (k : K) (m : M), ρ (AdjoinRoot.of χ k) m = k • m := fun k m => by
    rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
  have hρι : ∀ (b : AdjoinRoot P) (e : D), ρ (ι b) ((1 : K) ⊗ₜ e) = (1 : K) ⊗ₜ (θ b * e) := by
    have hext : (ρ.toRingHom.comp ι).comp (AdjoinRoot.mk P) =
        (((Algebra.lmul K M).toRingHom.comp
          (Algebra.TensorProduct.includeRight : D →ₐ[V] M).toRingHom).comp θ).comp
            (AdjoinRoot.mk P) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · apply LinearMap.ext
        intro m
        simp only [RingHom.comp_apply, AdjoinRoot.mk_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hιof, hρof]
        rw [AdjoinRoot.lift_of, AlgHom.commutes, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
          ← Algebra.smul_def, algebraMap_smul]
      · apply LinearMap.ext
        intro m
        simp only [RingHom.comp_apply, AdjoinRoot.mk_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root, hρroot]
        rfl
    intro b e
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
    have h1 := congrArg (fun F => F ((1 : K) ⊗ₜ e)) (RingHom.congr_fun hext p)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply', Algebra.TensorProduct.includeRight_apply] at h1
    rw [h1, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hθβ : ∀ w : W, θ (β w) = ψ w := fun w => RingHom.congr_fun hβ w
  let j : D →ₗ[W] M :=
    { toFun := fun e => (1 : K) ⊗ₜ e
      map_add' := fun a b => TensorProduct.tmul_add _ _ _
      map_smul' := fun w e => by
        show (1 : K) ⊗ₜ (ψ w * e) = ρ (lq (algebraMap W L w)) ((1 : K) ⊗ₜ e)
        rw [hlq, hρι, hθβ] }
  have hj : ∀ e : D, j e = (1 : K) ⊗ₜ e := fun _ => rfl
  have hloc : IsLocalizedModule (nonZeroDivisors V) (TensorProduct.mk V K D 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors V) K (TensorProduct.mk V K D 1)).mpr
      (TensorProduct.isBaseChange V D K)
  have hjinj : Function.Injective j := by
    intro a b hab
    obtain ⟨⟨s, hs⟩, hsab⟩ := hloc.exists_of_eq (x₁ := a) (x₂ := b) hab
    have h1 : algebraMap V D s * (a - b) = 0 := by
      rw [mul_sub, ← Algebra.smul_def, ← Algebra.smul_def]
      exact sub_eq_zero.mpr hsab
    rcases htf s (a - b) h1 with h | h
    · exact absurd h (nonZeroDivisors.ne_zero hs)
    · exact sub_eq_zero.mp h
  have hofnzd : ∀ s : V, s ≠ 0 → AdjoinRoot.of P s ∈ nonZeroDivisors (AdjoinRoot P) := by
    intro s hs
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def] at hz
      exact (smul_eq_zero.mp hz).resolve_left hs
    · rw [mul_comm, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def] at hz
      exact (smul_eq_zero.mp hz).resolve_left hs
  have hjloc : IsLocalizedModule (nonZeroDivisors W) j :=
    { map_units := improvementRank_isUnit_end (L := L)
      surj := fun m => by
        obtain ⟨⟨e, ⟨s, hs⟩⟩, hse⟩ := hloc.surj m
        obtain ⟨t, ht, b', hb'⟩ := improvementRank_dvd_algebraMap (W := W)
          (hofnzd s (nonZeroDivisors.ne_zero hs))
        refine ⟨⟨θ b' * e, ⟨t, mem_nonZeroDivisors_of_ne_zero ht⟩⟩, ?_⟩
        show ρ (lq (algebraMap W L t)) m = (1 : K) ⊗ₜ (θ b' * e)
        have hβt : β t = AdjoinRoot.of P s * b' := hb'.symm
        have hsm : ρ (ι (AdjoinRoot.of P s)) m = (1 : K) ⊗ₜ e := by
          rw [hιof, hρof, algebraMap_smul]
          exact hse
        rw [hlq, hβt, map_mul, mul_comm, map_mul, Module.End.mul_apply, hsm, hρι]
      exists_of_eq := fun h => ⟨1, by rw [hjinj h]⟩ }
  let ιW : AdjoinRoot P →ₗ[W] AdjoinRoot χ :=
    { toFun := ι
      map_add' := map_add ι
      map_smul' := fun w b => by
        show ι (β w * b) = lq (algebraMap W L w) * ι b
        rw [map_mul, hlq] }
  have hιloc : IsLocalizedModule (nonZeroDivisors W) ιW :=
    { map_units := improvementRank_isUnit_end (L := L)
      surj := fun q => by
        obtain ⟨s, hs, b0, hb0⟩ := hfrac q
        obtain ⟨t, ht, b', hb'⟩ := improvementRank_dvd_algebraMap (W := W) (hofnzd s hs)
        refine ⟨⟨b' * b0, ⟨t, mem_nonZeroDivisors_of_ne_zero ht⟩⟩, ?_⟩
        show lq (algebraMap W L t) * q = ι (b' * b0)
        have hβt : β t = AdjoinRoot.of P s * b' := hb'.symm
        rw [hlq, hβt, map_mul, map_mul, ← hb0]
        ring
      exists_of_eq := fun h => ⟨1, by rw [hιinj h]⟩ }
  have : Module.Finite L (AdjoinRoot χ) := Module.Finite.of_isLocalizedModule (nonZeroDivisors W) ιW
  have : Module.Finite K M := inferInstance
  have hcharM : LinearMap.charpoly ((LinearMap.lsmul (AdjoinRoot χ) M (AdjoinRoot.root χ)).restrictScalars K) = χ := by
    have h1 : (LinearMap.lsmul (AdjoinRoot χ) M (AdjoinRoot.root χ)).restrictScalars K = T := by
      apply LinearMap.ext
      intro m
      show ρ (AdjoinRoot.root χ) m = T m
      rw [hρroot]
    rw [h1]
    exact hχ.symm
  have hcharQ : LinearMap.charpoly ((LinearMap.lsmul (AdjoinRoot χ) (AdjoinRoot χ) (AdjoinRoot.root χ)).restrictScalars K) = χ := by
    let pb := AdjoinRoot.powerBasis' hχm
    have h1 : (LinearMap.lsmul (AdjoinRoot χ) (AdjoinRoot χ) (AdjoinRoot.root χ)).restrictScalars K =
        Algebra.lmul K (AdjoinRoot χ) pb.gen := by
      ext q
      rfl
    rw [h1, ← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply,
      charpoly_leftMulMatrix, AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hχm.ne_zero,
      hχm.leadingCoeff, inv_one, map_one, mul_one]
  have hMQ := improvement_finrank_eq_of_charpoly_eq (K := K) (K'' := L) hχm M (AdjoinRoot χ)
    (hcharM.trans hcharQ.symm)
  show Module.finrank W D ≤ d
  calc Module.finrank W D = Module.finrank W M :=
        (IsLocalizedModule.finrank_eq (nonZeroDivisors W) j le_rfl).symm
    _ = Module.finrank L M := (IsFractionRing.finrank_right_eq W L M).symm
    _ = Module.finrank L (AdjoinRoot χ) := hMQ
    _ = Module.finrank W (AdjoinRoot χ) := IsFractionRing.finrank_right_eq W L _
    _ = Module.finrank W (AdjoinRoot P) := IsLocalizedModule.finrank_eq (nonZeroDivisors W) ιW le_rfl
    _ ≤ d := hBrank

variable {D : Type u} [CommRing D] [IsLocalRing D]

theorem improvementRank_projectionRank_le (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) {x : D}
    (hx : x ∈ maximalIdeal D) {P : Polynomial (MvPowerSeries (Fin n) (ResidueField D))}
    (hPm : P.Monic) (hPd : P.natDegree = projectionRank D φ)
    (hPχ : P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) =
      projectionCharpoly D φ x)
    (c : Fin (n + 1) → ResidueField D) {d : ℕ}
    (hlow : ∀ m < d, MvPowerSeries.coeff (Finsupp.single (Fin.last n) m)
      (MvPowerSeries.subst (fun i => if i = Fin.last n then
          (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D))
        else MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n))
        ((improvementLastEquiv (ResidueField D) n).symm
          (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))) = 0)
    (hd : MvPowerSeries.coeff (Finsupp.single (Fin.last n) d)
      (MvPowerSeries.subst (fun i => if i = Fin.last n then
          (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D))
        else MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n))
        ((improvementLastEquiv (ResidueField D) n).symm
          (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))) ≠ 0) :
    projectionRank D (improvementSubst hD (φ.comp MvPowerSeries.C)
      (fun j => φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c (Fin.castSucc j))) * x)
      (improvement_newVar_mem hφ hx (c ∘ Fin.castSucc))) ≤ d := by
  classical
  let V := MvPowerSeries (Fin n) (ResidueField D)
  let ψ := improvementSubst hD (φ.comp MvPowerSeries.C)
      (fun j => φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c (Fin.castSucc j))) * x)
      (improvement_newVar_mem hφ hx (c ∘ Fin.castSucc))
  have hPx : P.eval₂ φ x = 0 := improvement_eval₂_eq_zero hD hφ hPχ
  obtain ⟨f, hfm, hfd, Ξ, hΞ⟩ :=
    improvementWeierstrass_exists hD hφ hx hPm hPd hPχ hPx c hlow hd
  have key : (letI := ψ.toModule; Module.finrank V D) ≤ d := by
    let _ : Algebra V D := φ.toAlgebra
    have hfin : Module.Finite V D := hφ.finite
    have : IsNoetherianRing D := hD.isNoetherianRing
    obtain ⟨n₀, ψ₀, hψ₀, htfψ₀⟩ := hD.exists_projection
    have htf : IsTorsionFreeVia D φ := unmixed_isTorsionFreeVia hψ₀ htfψ₀ hφ
    have hχ : P.map (algebraMap V (FractionRing V)) = genericCharpoly V D x := by
      rw [hPχ]
      unfold projectionCharpoly
      rw [dif_pos hfin]
    exact improvementRank_abstract (V := V) (W := V) (D := D) ψ x P hPm hPx htf hχ f hfm hfd Ξ hΞ
  have h1 : projectionRank D ψ = (letI := ψ.toModule; Module.finrank V D) := by
    let _ : Module V D := ψ.toModule
    have : FaithfulSMul V (FractionRing V) :=
      (faithfulSMul_iff_algebraMap_injective V _).mpr (IsFractionRing.injective V _)
    exact (TensorProduct.isBaseChange V D (FractionRing V)).finrank_eq
  rw [h1]
  exact key

end LocalInvariant

end LargeCharacteristic

end
