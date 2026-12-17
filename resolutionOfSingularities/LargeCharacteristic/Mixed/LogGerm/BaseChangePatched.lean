import LargeCharacteristic.LocalInvariant.BaseChangeCore
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.Taylor
import LargeCharacteristic.TaylorExistence
import LargeCharacteristic.PBasisResidue
import LargeCharacteristic.PBasisRegular
import LargeCharacteristic.RegularPIndependent
import LargeCharacteristic.PowerSeriesComplete
import LargeCharacteristic.SeriesParameters
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Foundations.RegularQuotient

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

section CompletionIso

variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {f : A →+* B}

private def baseChangePatched_lvl (hf : IsLocalCompletion f) (n : ℕ) :
    A ⧸ maximalIdeal A ^ n ≃+* B ⧸ maximalIdeal B ^ n :=
  RingEquiv.ofBijective (Ideal.quotientMap _ f (hf.comap_pow n).ge)
    ⟨Ideal.quotientMap_injective' (hf.comap_pow n).le, fun y => by
      obtain ⟨a, ha⟩ := hf.surjective_mod_pow n y
      exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.quotientMap_mk]; exact ha⟩⟩

private theorem baseChangePatched_lvl_mk (hf : IsLocalCompletion f) (n : ℕ) (a : A) :
    baseChangePatched_lvl hf n (Ideal.Quotient.mk (maximalIdeal A ^ n) a) =
      Ideal.Quotient.mk (maximalIdeal B ^ n) (f a) :=
  rfl

private theorem baseChangePatched_lvl_symm_mk (hf : IsLocalCompletion f) (n : ℕ) (a : A) :
    (baseChangePatched_lvl hf n).symm (Ideal.Quotient.mk (maximalIdeal B ^ n) (f a)) =
      Ideal.Quotient.mk (maximalIdeal A ^ n) a := by
  rw [RingEquiv.symm_apply_eq, baseChangePatched_lvl_mk hf]

private theorem baseChangePatched_factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hle : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h := SModEq.sub_mem.1 (s.2 hle)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  rw [← neg_sub]
  exact neg_mem h

private theorem baseChangePatched_inv_compat (hf : IsLocalCompletion f) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal A) hle).comp
        (((baseChangePatched_lvl hf n).symm : B ⧸ maximalIdeal B ^ n →+* _).comp
          (Ideal.Quotient.mk _)) =
      ((baseChangePatched_lvl hf m).symm : B ⧸ maximalIdeal B ^ m →+* _).comp (Ideal.Quotient.mk _) := by
  refine RingHom.ext fun b => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((baseChangePatched_lvl hf n).symm (Ideal.Quotient.mk _ b))
  have hb : Ideal.Quotient.mk (maximalIdeal B ^ n) (f a) = Ideal.Quotient.mk _ b := by
    rw [← baseChangePatched_lvl_mk hf, ha, RingEquiv.apply_symm_apply]
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [← ha, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, RingEquiv.eq_symm_apply,
    baseChangePatched_lvl_mk hf]
  have := congrArg (Ideal.Quotient.factorPow (maximalIdeal B) hle) hb
  rwa [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at this

private def baseChangePatched_inv (hf : IsLocalCompletion f) :
    B →+* AdicCompletion (maximalIdeal A) A :=
  AdicCompletion.liftRingHom (maximalIdeal A)
    (fun n => ((baseChangePatched_lvl hf n).symm : B ⧸ maximalIdeal B ^ n →+* _).comp
      (Ideal.Quotient.mk _))
    (baseChangePatched_inv_compat hf)

private theorem baseChangePatched_evalₐ_inv (hf : IsLocalCompletion f) (n : ℕ) (b : B) :
    AdicCompletion.evalₐ (maximalIdeal A) n (baseChangePatched_inv hf b) =
      (baseChangePatched_lvl hf n).symm (Ideal.Quotient.mk _ b) :=
  AdicCompletion.evalₐ_liftRingHom (maximalIdeal A) _ (baseChangePatched_inv_compat hf) n b

private theorem baseChangePatched_exists_equiv (hf : IsLocalCompletion f) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* B,
      ∀ a, e (algebraMap A (AdicCompletion (maximalIdeal A) A) a) = f a := by
  have := hf.isAdicComplete
  let Φ : AdicCompletion (maximalIdeal A) A →+* B :=
    IsAdicComplete.liftRingHom (maximalIdeal B)
      (fun n => ((baseChangePatched_lvl hf n) : A ⧸ maximalIdeal A ^ n →+* _).comp
        (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom)
      (by
        intro m n hle
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← baseChangePatched_factorPow_evalₐ _ hle x]
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
          (AdicCompletion.evalₐ (maximalIdeal A) n x)
        rw [← ha, baseChangePatched_lvl_mk hf, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
          Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, baseChangePatched_lvl_mk hf])
  have hΦ : ∀ n x, Ideal.Quotient.mk (maximalIdeal B ^ n) (Φ x) =
      baseChangePatched_lvl hf n (AdicCompletion.evalₐ (maximalIdeal A) n x) := fun n x => by
    exact IsAdicComplete.mk_liftRingHom _ _ _ n x
  have h1 : ∀ x, baseChangePatched_inv hf (Φ x) = x := fun x =>
    AdicCompletion.ext_evalₐ fun n => by
      rw [baseChangePatched_evalₐ_inv, hΦ, RingEquiv.symm_apply_apply]
  have h2 : ∀ b, Φ (baseChangePatched_inv hf b) = b := fun b => by
    rw [← sub_eq_zero]
    refine IsHausdorff.haus hf.isAdicComplete.toIsHausdorff _ fun n => ?_
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      hΦ, baseChangePatched_evalₐ_inv, RingEquiv.apply_symm_apply, sub_self]
  refine ⟨RingEquiv.ofRingHom Φ (baseChangePatched_inv hf) (RingHom.ext h2) (RingHom.ext h1),
    fun a => ?_⟩
  show Φ _ = _
  rw [← h2 (f a)]
  congr 1
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [baseChangePatched_evalₐ_inv, baseChangePatched_lvl_symm_mk, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of]

end CompletionIso

section Series

variable {σ k : Type*} [Field k]

private theorem baseChangePatched_map_pow_le {R : Type*} [CommRing R] (f : MvPowerSeries σ k →+* R)
    (I : Ideal R) (hf : ∀ g, MvPowerSeries.constantCoeff g = 0 → f g ∈ I) (N : ℕ) :
    (seriesMaximalIdeal σ k ^ N).map f ≤ I ^ N := by
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono
    (Ideal.map_le_iff_le_comap.2 fun g hg => hf g (mem_seriesMaximalIdeal.1 hg)) N

private theorem baseChangePatched_hom_ext [Finite σ] {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] {f g : MvPowerSeries σ k →+* R}
    (hC : ∀ c, f (MvPowerSeries.C c) = g (MvPowerSeries.C c))
    (hX : ∀ s, f (MvPowerSeries.X s) = g (MvPowerSeries.X s))
    (hXI : ∀ s, f (MvPowerSeries.X s) ∈ I)
    (hf : ∀ h, MvPowerSeries.constantCoeff h = 0 → f h ∈ I)
    (hg : ∀ h, MvPowerSeries.constantCoeff h = 0 → g h ∈ I) : f = g := by
  obtain ⟨Φ, -, hΦ⟩ := substitution_existsUnique (f.comp MvPowerSeries.C) I
    (fun s => f (MvPowerSeries.X s)) hXI
  have h1 := hΦ f ⟨rfl, fun s => rfl, baseChangePatched_map_pow_le f I hf⟩
  have h2 := hΦ g ⟨RingHom.ext fun c => (hC c).symm, fun s => (hX s).symm,
    baseChangePatched_map_pow_le g I hg⟩
  exact h1.trans h2.symm

private theorem baseChangePatched_sub_C_mem {R : Type*} [CommRing R] (f : MvPowerSeries σ k →+* R)
    (I : Ideal R) (hf : ∀ g, MvPowerSeries.constantCoeff g = 0 → f g ∈ I)
    (x : MvPowerSeries σ k) :
    f x - f (MvPowerSeries.C (MvPowerSeries.constantCoeff x)) ∈ I := by
  rw [← map_sub]
  apply hf
  simp

end Series

section Deriv

variable {A R : Type*} [CommSemiring A] [CommRing R] [Algebra A R]

private theorem baseChangePatched_deriv_pow {p : ℕ} (hp : (p : R) = 0) (d : Derivation A R R)
    (x : R) : d (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, hp, zero_mul]

private theorem baseChangePatched_deriv_monomial {ι : Type*} (d : Derivation A R R) (c : ι → R)
    (hc : ∀ i, d (c i) = 0) (μ : ι →₀ ℕ) : d (PBasis.monomial c μ) = 0 := by
  unfold PBasis.monomial
  rw [Finsupp.prod]
  refine Finset.prod_induction _ (fun x => d x = 0) (fun x y hx hy => ?_)
    (Derivation.map_one_eq_zero d) fun i _ => ?_
  · rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  · rw [Derivation.leibniz_pow, hc i, smul_zero, smul_zero]

private theorem baseChangePatched_deriv_sq [IsLocalRing R] (d : Derivation A R R) {z : R}
    (hz : z ∈ maximalIdeal R ^ 2) : d z ∈ maximalIdeal R := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hy)
  · rw [map_add]
    exact add_mem ha hb

private theorem baseChangePatched_linearIndependent [IsLocalRing R] {ι : Type*} [Fintype ι]
    (x : ι → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hind : ∀ a : ι → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a ha using fun i => residue_surjective (c i)
  have hsum : ∑ i, a i * x i ∈ maximalIdeal R :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)
  have hzero : (maximalIdeal R).toCotangent ⟨∑ i, a i * x i, hsum⟩ = 0 := by
    have e : (⟨∑ i, a i * x i, hsum⟩ : maximalIdeal R) =
        ∑ i, a i • (⟨x i, hx i⟩ : maximalIdeal R) := by
      ext1
      simp [smul_eq_mul]
    rw [e, map_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← ha i, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  rw [Ideal.toCotangent_eq_zero] at hzero
  rw [← ha i, residue_eq_zero_iff]
  exact hind a hzero i

end Deriv

section Series2

variable {σ k : Type*} [Field k]

private theorem baseChangePatched_mem_of_cont {R : Type*} [CommRing R] {g : MvPowerSeries σ k →+* R}
    {I : Ideal R} (hg : ∀ N : ℕ, (seriesMaximalIdeal σ k ^ N).map g ≤ I ^ N)
    (h : MvPowerSeries σ k) (hh : MvPowerSeries.constantCoeff h = 0) : g h ∈ I := by
  have h1 := hg 1
  rw [pow_one, pow_one] at h1
  exact h1 (Ideal.mem_map_of_mem _ (mem_seriesMaximalIdeal.2 hh))

private theorem baseChangePatched_map_span_X_le {R : Type*} [CommRing R]
    (g : MvPowerSeries σ k →+* R) (I : Ideal R) (h : ∀ s, g (MvPowerSeries.X s) ∈ I) :
    (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ k))).map g ≤ I := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact h s

private theorem baseChangePatched_mem_maximalIdeal {g : MvPowerSeries σ k}
    (hg : MvPowerSeries.constantCoeff g = 0) : g ∈ maximalIdeal (MvPowerSeries σ k) := by
  rw [← seriesMaximalIdeal_eq]
  exact mem_seriesMaximalIdeal.2 hg

private theorem baseChangePatched_coeff_single_eq_zero [Fintype σ] {g : MvPowerSeries σ k}
    (hg : g ∈ maximalIdeal (MvPowerSeries σ k) ^ 2) (v : σ) :
    MvPowerSeries.coeff (Finsupp.single v 1) g = 0 := by
  rw [← seriesMaximalIdeal_eq, ← le_seriesOrder_iff_mem_pow] at hg
  apply MvPowerSeries.coeff_of_lt_order
  rw [Finsupp.degree_single]
  exact lt_of_lt_of_le (by norm_cast) hg

private theorem baseChangePatched_X_independent {τ : Type*} [Fintype σ] [Fintype τ]
    (a : σ → MvPowerSeries (σ ⊕ τ) k)
    (ha : ∑ i, a i * MvPowerSeries.X (Sum.inl i) ∈ maximalIdeal (MvPowerSeries (σ ⊕ τ) k) ^ 2)
    (i : σ) : a i ∈ maximalIdeal (MvPowerSeries (σ ⊕ τ) k) := by
  classical
  have hsplit : ∑ i, a i * MvPowerSeries.X (Sum.inl i) =
      ∑ i, MvPowerSeries.C (MvPowerSeries.constantCoeff (a i)) * MvPowerSeries.X (Sum.inl i) +
        ∑ i, (a i - MvPowerSeries.C (MvPowerSeries.constantCoeff (a i))) *
          MvPowerSeries.X (Sum.inl i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ i, (a i - MvPowerSeries.C (MvPowerSeries.constantCoeff (a i))) *
      MvPowerSeries.X (Sum.inl i) ∈ maximalIdeal (MvPowerSeries (σ ⊕ τ) k) ^ 2 := by
    rw [pow_two]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul
      (baseChangePatched_mem_maximalIdeal (by simp)) (baseChangePatched_mem_maximalIdeal (by simp))
  have h3 : ∑ i, MvPowerSeries.C (MvPowerSeries.constantCoeff (a i)) *
      MvPowerSeries.X (Sum.inl i) ∈ maximalIdeal (MvPowerSeries (σ ⊕ τ) k) ^ 2 := by
    have h4 := sub_mem ha h2
    rwa [hsplit, add_sub_cancel_right] at h4
  have h5 := baseChangePatched_coeff_single_eq_zero h3 (Sum.inl i)
  rw [map_sum] at h5
  simp only [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_X, Sum.inl.injEq,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h5
  exact baseChangePatched_mem_maximalIdeal h5

end Series2

universe u

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [IsLocalRing O₁] [IsNoetherianRing O₁] [CommRing O₂]
  [IsLocalRing O₂] [IsNoetherianRing O₂] [CommRing D₁] [IsLocalRing D₁] [CommRing D₂]
  [IsLocalRing D₂] {p : ℕ} [Fact p.Prime] [CharP (ResidueField D₁) p] [CharP (ResidueField D₂) p]

open Classical in

theorem baseChangePatched_exists_tayData (hD₁ : IsClassDD D₁) [IsNoetherianRing D₂]
    [IsAdicComplete (maximalIdeal D₂) D₂] [CharP D₂ p] (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat) {θ : D₁ →+* D₂}
    (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁) (hb : IsPBasis p (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    {n : ℕ} {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁}
    (hφ₁ : IsReductionProjection D₁ φ₁)
    (hφ₁b : ∀ i, φ₁ (MvPowerSeries.C (residue D₁ (ι₁ (b i)))) = ι₁ (b i)) :
    ∃ (s : Set ιB) (e : ℕ) (φ₂ : MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField D₂) →+* D₂)
      (θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+*
        MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField D₂))
      (j : ResidueField D₁ →+* ResidueField D₂),
      s.Finite ∧ IsTayMap p j (fun i => residue D₁ (ι₁ (b i))) s θ₀ ∧ Function.Injective θ₀ ∧
      φ₂.comp θ₀ = θ.comp φ₁ ∧ (∀ c, residue D₂ (φ₂ (MvPowerSeries.C c)) = c) ∧
      (∀ v, φ₂ (MvPowerSeries.X v) ∈ maximalIdeal D₂) ∧
      (∀ y : D₂, ∃ v, y - φ₂ v ∈ (maximalIdeal D₁).map θ) ∧
      (∀ v, φ₂ v ∈ (maximalIdeal D₁).map θ →
        v ∈ Ideal.span (Set.range fun k => θ₀ (MvPowerSeries.X k))) ∧
      maximalIdeal D₂ ≤
        (maximalIdeal D₁).map θ ⊔ Ideal.span (Set.range fun v => φ₂ (MvPowerSeries.X v)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have : IsNoetherianRing D₁ := hD₁.isNoetherianRing
  have : IsLocalHom ι₁ := baseChange_isLocalHom_of_isLocalCompletion hι₁
  have : IsLocalHom ι₂ := baseChange_isLocalHom_of_isLocalCompletion hι₂
  have : CharP D₁ p := baseChange_charP_of_isClassDD hD₁
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hm₂ : (maximalIdeal O₂).map ι₂ = maximalIdeal D₂ :=
    baseChange_map_maximalIdeal_of_isLocalCompletion hι₂
  have hθx : ∀ x, θ (ι₁ x) = ι₂ (ρ x) := fun x => RingHom.congr_fun hθ x
  have hθm : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.comp_apply]
    exact map_nonunit ι₂ _ (map_nonunit ρ x hx)
  have : IsLocalHom θ := ((local_hom_TFAE θ).out 3 1).mp hθm
  obtain ⟨j, hjdef⟩ : ∃ j : ResidueField D₁ →+* ResidueField D₂, j = ResidueField.map θ :=
    ⟨_, rfl⟩
  have hj : ∀ x, j (residue D₁ x) = residue D₂ (θ x) := fun x => by
    rw [hjdef, ResidueField.map_residue]
  have hβ : IsPBasis p fun i => residue D₁ (ι₁ (b i)) := by
    have hsurj : Function.Surjective (ResidueField.map ι₁) := fun c => by
      obtain ⟨a, ha⟩ := baseChange_residue_surjective_of_isLocalCompletion hι₁ c
      exact ⟨residue O₁ a, by rw [ResidueField.map_residue, ha]⟩
    have := RegularPIndependent.isPBasis_map hp.ne_zero
      (RingEquiv.ofBijective (ResidueField.map ι₁) ⟨(ResidueField.map ι₁).injective, hsurj⟩) hb
    convert this using 2 with i
    exact (ResidueField.map_residue ι₁ (b i)).symm
  obtain ⟨f, hfdef⟩ : ∃ f : ιB → ResidueField D₂, f = fun i => j (residue D₁ (ι₁ (b i))) :=
    ⟨_, rfl⟩
  have hfρ : ∀ i, residue D₂ (ι₂ (ρ (b i))) = f i := fun i => by
    simp only [hfdef]
    rw [hj, hθx]
  obtain ⟨B0, hB0⟩ := zorn_subset {B : Set ιB | IsPIndependent p fun i : B => f i}
    (by
      intro c hcS hc
      by_cases hne : c.Nonempty
      · exact ⟨⋃₀ c, PBasis.isPIndependent_sUnion_restrict f hc hne hcS,
          fun s hs => Set.subset_sUnion_of_mem hs⟩
      · refine ⟨∅, isPIndependent_of_isEmpty hp.ne_zero _, fun s hs => ?_⟩
        exact absurd ⟨s, hs⟩ hne)
  have hB0ind : IsPIndependent p fun i : B0 => f i := hB0.1
  have hcomb : ∀ i, f i ∈ PBasis.combinations p fun k : B0 => f k := by
    intro i
    by_contra hi
    have hins := PBasis.isPIndependent_insert_restrict hB0ind hi
    have hsub : insert i B0 ⊆ B0 := hB0.2 hins (Set.subset_insert i B0)
    exact hi (PBasis.mem_combinations (⟨i, hsub (Set.mem_insert i B0)⟩ : B0))
  choose a _ ha using hcomb

  have := hS
  have hpO₁ : ((p : ℕ) : O₁) ∈ maximalIdeal O₁ := by
    rw [← residue_eq_zero_iff]
    apply (ResidueField.map ι₁).injective
    rw [ResidueField.map_residue, map_natCast, map_natCast, CharP.cast_eq_zero, map_zero]
  have hpS : ((p : ℕ) : O₂ ⧸ ((maximalIdeal O₁).map ρ)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ)), ← map_natCast ρ, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem ρ hpO₁
  choose ℓ hℓ using baseChange_residue_surjective_of_isLocalCompletion hι₂
  obtain ⟨c, hcdef⟩ : ∃ c : ιB → O₂, c = fun i =>
      (a i).sum fun μ x => ℓ x ^ p * PBasis.monomial (fun k : B0 => ρ (b k)) μ := ⟨_, rfl⟩
  have hcres : ∀ i, residue D₂ (ι₂ (c i)) = f i := by
    intro i
    rw [← ha i, hcdef]
    simp only [Finsupp.sum, map_sum, map_mul, map_pow, PBasis.map_monomial, hℓ,
      PBasis.combination]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 2
    funext k
    exact hfρ k
  have hcm : ∀ i, ρ (b i) - c i ∈ maximalIdeal O₂ := by
    intro i
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 : ι₂ (ρ (b i) - c i) ∈ maximalIdeal D₂ := by
      rw [← residue_eq_zero_iff, map_sub, map_sub, hfρ, hcres, sub_self]
    exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h1) (hu.map ι₂)
  have hmS₀ : (maximalIdeal O₂).map (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ)) = maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ)) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨u0, hu0⟩ : ∃ u0 : ιB → O₂ ⧸ ((maximalIdeal O₁).map ρ), ∀ i, u0 i = Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b i) - c i) :=
    ⟨_, fun _ => rfl⟩
  have hu0m : ∀ i, u0 i ∈ maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ)) := fun i => by
    rw [hu0, ← hmS₀]
    exact Ideal.mem_map_of_mem _ (hcm i)
  have hdB0 : ∀ i, i ∉ B0 → ∀ k : B0, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b k))) = 0 := by
    intro i hi k
    rw [hd, if_neg]
    rintro rfl
    exact hi k.2
  have hdc : ∀ i, i ∉ B0 → ∀ i', d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (c i')) = 0 := by
    intro i hi i'
    rw [hcdef]
    simp only [Finsupp.sum, map_sum, map_mul, map_pow, PBasis.map_monomial]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [Derivation.leibniz, baseChangePatched_deriv_pow hpS,
      baseChangePatched_deriv_monomial (d i) (⇑(Ideal.Quotient.mk ((maximalIdeal O₁).map ρ)) ∘ fun k : B0 => ρ (b k))
        (fun k => hdB0 i hi k), smul_zero, smul_zero, add_zero]
  have hdu : ∀ i, i ∉ B0 → ∀ i', d i (u0 i') = if i' = i then 1 else 0 := by
    intro i hi i'
    rw [hu0, map_sub, map_sub, hd, hdc i hi, sub_zero]
  have hind : ∀ (T : Set ιB) [Fintype T], T ⊆ B0ᶜ → ∀ a' : T → O₂ ⧸ ((maximalIdeal O₁).map ρ),
      ∑ y, a' y * u0 y ∈ maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ)) ^ 2 → ∀ x, a' x ∈ maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ)) := by
    intro T _ hT a' hmem x
    have key := baseChangePatched_deriv_sq (d x) hmem
    have hsum : d x (∑ y, a' y * u0 y) = a' x + ∑ y : T, u0 y * d x (a' y) := by
      rw [map_sum]
      simp only [Derivation.leibniz, smul_eq_mul, hdu x (hT x.2), Finset.sum_add_distrib,
        mul_ite, mul_one, mul_zero, Subtype.val_inj, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
    rw [hsum] at key
    have h2 : ∑ y : T, u0 y * d x (a' y) ∈ maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ)) :=
      Ideal.sum_mem _ fun y _ => Ideal.mul_mem_right _ _ (hu0m y)
    simpa using sub_mem key h2
  have hcardle : ∀ (T : Set ιB) [Fintype T], T ⊆ B0ᶜ →
      Fintype.card T ≤ Module.finrank (ResidueField (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (CotangentSpace (O₂ ⧸ ((maximalIdeal O₁).map ρ))) :=
    fun T _ hT => (baseChangePatched_linearIndependent (fun y : T => u0 y) (fun y => hu0m y)
      (hind T hT)).fintype_card_le_finrank
  have hsfin : (B0ᶜ : Set ιB).Finite := by
    by_contra hinf
    have : Infinite (B0ᶜ : Set ιB) := Set.infinite_coe_iff.mpr hinf
    obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq (B0ᶜ : Set ιB)
      (Module.finrank (ResidueField (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (CotangentSpace (O₂ ⧸ ((maximalIdeal O₁).map ρ))) + 1)
    have hT : (↑(F.map (Function.Embedding.subtype _)) : Set ιB) ⊆ B0ᶜ := by
      intro x hx
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    have hle := hcardle _ hT
    simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_map, hF] at hle
    omega
  have : Fintype (B0ᶜ : Set ιB) := hsfin.fintype
  have hv := baseChangePatched_linearIndependent (fun y : (B0ᶜ : Set ιB) => u0 y) (fun y => hu0m y)
    (hind _ subset_rfl)
  have : Finite (Module.Basis.sumExtendIndex hv) := by
    have h := Module.Finite.finite_basis (Module.Basis.sumExtend hv)
    exact @Finite.of_injective _ ((B0ᶜ : Set ιB) ⊕ Module.Basis.sumExtendIndex hv) h Sum.inr
      Sum.inr_injective
  obtain ⟨e, eT⟩ : ∃ e : ℕ, Nonempty (Module.Basis.sumExtendIndex hv ≃ Fin e) :=
    ⟨_, ⟨Finite.equivFin _⟩⟩
  obtain ⟨eT⟩ := eT
  obtain ⟨bz, hbz⟩ : ∃ bz : Module.Basis ((B0ᶜ : Set ιB) ⊕ Fin e) (ResidueField (O₂ ⧸ ((maximalIdeal O₁).map ρ)))
      (CotangentSpace (O₂ ⧸ ((maximalIdeal O₁).map ρ))), bz = (Module.Basis.sumExtend hv).reindex
        (Equiv.sumCongr (Equiv.refl _) eT) := ⟨_, rfl⟩
  have hbz_inl : ∀ y, bz (Sum.inl y) = (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))).toCotangent ⟨u0 y, hu0m y⟩ := by
    intro y
    rw [hbz]
    simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply,
      Module.Basis.extend_apply_self]
    erw [Equiv.symm_symm, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.sumDiffSubset_apply_inl]
    rfl
  have hcard : Fintype.card ((B0ᶜ : Set ιB) ⊕ Fin e) =
      Module.finrank (ResidueField (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (CotangentSpace (O₂ ⧸ ((maximalIdeal O₁).map ρ))) :=
    (Module.finrank_eq_card_basis bz).symm
  choose w hw using fun i : Fin e => Ideal.toCotangent_surjective (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (bz (Sum.inr i))
  obtain ⟨z0, hz0def⟩ : ∃ z0 : (B0ᶜ : Set ιB) ⊕ Fin e → maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ)),
      z0 = Sum.elim (fun y : (B0ᶜ : Set ιB) => ⟨u0 y, hu0m y⟩) w := ⟨_, rfl⟩
  have hz0 : ∀ x, (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))).toCotangent (z0 x) = bz x := by
    rintro (y | i)
    · rw [hz0def, Sum.elim_inl, hbz_inl]
    · rw [hz0def, Sum.elim_inr, hw]
  have hspan0 : Ideal.span (Set.range fun x => (z0 x : (O₂ ⧸ ((maximalIdeal O₁).map ρ)))) = maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ)) := by
    have h1 : Submodule.span (ResidueField (O₂ ⧸ ((maximalIdeal O₁).map ρ)))
        ((maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))).toCotangent '' Set.range z0) = ⊤ := by
      rw [← Set.range_comp]
      have : (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))).toCotangent ∘ z0 = bz := funext hz0
      rw [this]
      exact bz.span_eq
    rw [CotangentSpace.span_image_eq_top_iff] at h1
    have h2 := congrArg (Submodule.map (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))).subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h2
    exact h2
  have hdim0 : ringKrullDim (O₂ ⧸ ((maximalIdeal O₁).map ρ)) = (Fintype.card ((B0ᶜ : Set ιB) ⊕ Fin e) : WithBot ℕ∞) := by
    rw [hcard, ← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      IsRegularLocalRing.spanFinrank_maximalIdeal]

  have hIJ : ((maximalIdeal D₁).map θ) = ((maximalIdeal O₁).map ρ).map ι₂ := by
    rw [← hm₁, Ideal.map_map, hθ, ← Ideal.map_map]
  have hIm : ((maximalIdeal D₁).map θ) ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D₂).ne_top hθm
  have : Nontrivial (D₂ ⧸ ((maximalIdeal D₁).map θ)) := Ideal.Quotient.nontrivial_iff.mpr hIm
  have : IsLocalRing (D₂ ⧸ ((maximalIdeal D₁).map θ)) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : CharP (O₂ ⧸ ((maximalIdeal O₁).map ρ)) p := PBasisRegular.charP_of_cast_eq_zero hpS
  obtain ⟨e₂, he₂⟩ := baseChangePatched_exists_equiv hι₂
  obtain ⟨eq, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ))
    Ideal.Quotient.mk_surjective (maximalIdeal O₂) (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))) hmS₀
  have hker : ((maximalIdeal D₁).map θ) = ((RingHom.ker (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ))).map
      (algebraMap O₂ (AdicCompletion (maximalIdeal O₂) O₂))).map (e₂ : _ →+* D₂) := by
    rw [Ideal.mk_ker, Ideal.map_map, hIJ]
    congr 1
    exact (RingHom.ext he₂).symm
  obtain ⟨E⟩ : Nonempty ((D₂ ⧸ ((maximalIdeal D₁).map θ)) ≃+* AdicCompletion (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (O₂ ⧸ ((maximalIdeal O₁).map ρ))) :=
    ⟨(Ideal.quotientEquiv _ _ e₂ hker).symm.trans eq⟩
  have hdimS : ringKrullDim (D₂ ⧸ ((maximalIdeal D₁).map θ)) = (Fintype.card ((B0ᶜ : Set ιB) ⊕ Fin e) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv E, completion_ringKrullDim (O₂ ⧸ ((maximalIdeal O₁).map ρ)) p, hdim0]
  have : IsAdicComplete (maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ))) (D₂ ⧸ ((maximalIdeal D₁).map θ)) := by
    have h := (IsAdicComplete.congr_ringEquiv (maximalIdeal _) E.symm).mpr inferInstance
    have hm : Ideal.map E.symm (maximalIdeal _) = maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) :=
      map_maximalIdeal_of_surjective E.symm.toRingHom E.symm.surjective
    rwa [hm] at h
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : (O₂ ⧸ ((maximalIdeal O₁).map ρ)) →+* D₂ ⧸ ((maximalIdeal D₁).map θ), ∀ x, ψ₀ (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) x) =
      Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (ι₂ x) :=
    ⟨Ideal.quotientMap _ ι₂ (Ideal.map_le_iff_le_comap.1 hIJ.ge), fun x => Ideal.quotientMap_mk⟩
  have hmaxS : maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) = (maximalIdeal D₂).map (Ideal.Quotient.mk ((maximalIdeal D₁).map θ)) :=
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hψ₀max : (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))).map ψ₀ = maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) := by
    have hc : ψ₀.comp (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ)) = (Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp ι₂ :=
      RingHom.ext hψ₀
    rw [← hmS₀, Ideal.map_map, hc, ← Ideal.map_map, hm₂, hmaxS]
  have hspanS : Ideal.span (Set.range fun x => ψ₀ (z0 x)) = maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) := by
    have h := congrArg (Ideal.map ψ₀) hspan0
    rw [Ideal.map_span, hψ₀max, ← Set.range_comp] at h
    exact h

  have hfinj : Function.Injective fun k : B0 => f k := by
    intro k k' hkk
    have hres : ∀ k : B0, ∀ μ ∈ (Finsupp.single (Finsupp.single k 1)
        (1 : ResidueField D₂)).support, PBasis.IsRestricted p μ := by
      intro k μ hμ
      have hμ' := Finset.mem_singleton.1 (Finsupp.support_single_subset hμ)
      subst hμ'
      intro i
      rw [Finsupp.single_apply]
      split_ifs
      · exact hp.one_lt
      · exact hp.pos
    have hcomb1 : ∀ k : B0, PBasis.combination p (fun k : B0 => f k)
        (Finsupp.single (Finsupp.single k 1) 1) = f k := by
      intro k
      rw [PBasis.combination_single hp.ne_zero, one_pow, one_mul, PBasis.monomial,
        Finsupp.prod_single_index (by rw [pow_zero]), pow_one]
    have h1 := hB0ind.eq_of_combination_eq (hres k) (hres k')
      (by rw [hcomb1, hcomb1]; exact hkk)
    exact Finsupp.single_left_injective one_ne_zero (Finsupp.single_left_injective one_ne_zero h1)
  have hT0ind : IsPIndependent p (Subtype.val : Set.range (fun k : B0 => f k) → ResidueField D₂) :=
    IsPIndependent.comp_equiv (Equiv.ofInjective _ hfinj) hB0ind
  obtain ⟨Bκ, hT0Bκ, hBκ⟩ := PBasis.exists_isPBasis_superset hT0ind
  obtain ⟨lift, hlift⟩ : ∃ lift : ResidueField D₂ → D₂, lift = fun x =>
      if hx : x ∈ Set.range (fun k : B0 => f k) then θ (ι₁ (b (hx.choose : B0)))
      else ι₂ (ℓ x) := ⟨_, rfl⟩
  have hliftres : ∀ x, residue D₂ (lift x) = x := by
    intro x
    rw [hlift]
    dsimp only
    split_ifs with hx
    · rw [hθx, hfρ]
      exact hx.choose_spec
    · exact hℓ x
  obtain ⟨i₂, ⟨hi₂res, hi₂B⟩, -⟩ := coefficientField_existsUnique hBκ
    (fun x : Bκ => lift x) (fun x => hliftres x)
  have hi₂f : ∀ k : B0, i₂ (f k) = θ (ι₁ (b k)) := by
    intro k
    have hk : f k ∈ Bκ := hT0Bκ ⟨k, rfl⟩
    have h1 := hi₂B ⟨f k, hk⟩
    simp only at h1
    rw [h1, hlift]
    dsimp only
    have hx : f k ∈ Set.range (fun k : B0 => f k) := ⟨k, rfl⟩
    rw [dif_pos hx]
    have h2 : (hx.choose : B0) = k := hfinj hx.choose_spec
    rw [h2]

  obtain ⟨U, hU⟩ : ∃ U : ιB → D₂, U = fun i => θ (ι₁ (b i)) - i₂ (f i) := ⟨_, rfl⟩
  choose o ho using fun i : Fin e => Ideal.Quotient.mk_surjective ((w i : (O₂ ⧸ ((maximalIdeal O₁).map ρ))))
  have hφ₁loc : IsLocalHom φ₁ := hφ₁.isProjection.isLocalHom
  have hφ₁X : ∀ k, φ₁ (MvPowerSeries.X k) ∈ maximalIdeal D₁ := fun k =>
    map_nonunit φ₁ _ (by
      rw [← seriesMaximalIdeal_eq]
      exact X_mem_seriesMaximalIdeal k)
  have hθφ₁X : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ ((maximalIdeal D₁).map θ) := fun k =>
    Ideal.mem_map_of_mem θ (hφ₁X k)
  have hUm : ∀ i, U i ∈ maximalIdeal D₂ := by
    intro i
    rw [← residue_eq_zero_iff, hU]
    dsimp only
    rw [map_sub, hθx, hfρ, hi₂res, sub_self]
  have hom : ∀ i, ι₂ (o i) ∈ maximalIdeal D₂ := by
    intro i
    refine map_nonunit ι₂ _ ?_
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := (w i).2
    rw [mem_maximalIdeal, mem_nonunits_iff, ← ho i] at h1
    exact h1 (hu.map _)
  obtain ⟨y2, hy2⟩ : ∃ y2 : Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e) → D₂,
      y2 = Sum.elim (fun k => θ (φ₁ (MvPowerSeries.X k)))
        (Sum.elim (fun x : (B0ᶜ : Set ιB) => U x) (fun i => ι₂ (o i))) := ⟨_, rfl⟩
  have hy2m : ∀ v, y2 v ∈ maximalIdeal D₂ := by
    rintro (k | x | i)
    · rw [hy2, Sum.elim_inl]
      exact hθm (hθφ₁X k)
    · rw [hy2, Sum.elim_inr, Sum.elim_inl]
      exact hUm x
    · rw [hy2, Sum.elim_inr, Sum.elim_inr]
      exact hom i

  have hcomp2 : ∀ x : (B0ᶜ : Set ιB), ι₂ (c x) - i₂ (f x) ∈ maximalIdeal D₂ ^ 2 := by
    intro x
    have h1 : ι₂ (c x) - i₂ (f x) = (a x).sum fun μ t =>
        (ι₂ (ℓ t) - i₂ t) ^ p * PBasis.monomial (fun k : B0 => θ (ι₁ (b k))) μ := by
      conv_lhs => rw [← ha x, hcdef]
      simp only [PBasis.combination, Finsupp.sum, map_sum, map_mul, map_pow,
        PBasis.map_monomial, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [sub_pow_char, sub_mul]
      congr 3
      · funext k
        simp [hθx]
      · funext k
        simp [hi₂f]
    rw [h1]
    refine Ideal.sum_mem _ fun μ _ => Ideal.mul_mem_right _ _ ?_
    refine Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow ?_ p)
    rw [← residue_eq_zero_iff, map_sub, hℓ, hi₂res, sub_self]
  have hgen : ∀ x : (B0ᶜ : Set ιB) ⊕ Fin e,
      Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (y2 (Sum.inr x)) - ψ₀ (z0 x) ∈ maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) ^ 2 := by
    rintro (x | i)
    · have h1 : Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (y2 (Sum.inr (Sum.inl x))) - ψ₀ (z0 (Sum.inl x)) =
          Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (ι₂ (c x) - i₂ (f x)) := by
        rw [hy2, hz0def]
        simp only [Sum.elim_inr, Sum.elim_inl]
        rw [hu0, hψ₀, hU]
        simp only [map_sub]
        rw [hθx]
        ring
      rw [h1, hmaxS, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (hcomp2 x)
    · have h1 : Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (y2 (Sum.inr (Sum.inr i))) - ψ₀ (z0 (Sum.inr i)) = 0 := by
        rw [hy2, hz0def]
        simp only [Sum.elim_inr]
        rw [← ho i, hψ₀, sub_self]
      rw [h1]
      exact zero_mem _
  have hspanY : Ideal.span (Set.range fun x : (B0ᶜ : Set ιB) ⊕ Fin e =>
      Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (y2 (Sum.inr x))) = maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨x, rfl⟩
      rw [hmaxS]
      exact Ideal.mem_map_of_mem _ (hy2m _)
    · refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
      rw [← hspanS, Ideal.span_le]
      rintro _ ⟨x, rfl⟩
      have h1 := hgen x
      rw [hspanS, Ideal.smul_eq_mul, ← pow_two]
      have h2 : ψ₀ (z0 x) = Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (y2 (Sum.inr x)) -
          (Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (y2 (Sum.inr x)) - ψ₀ (z0 x)) := by ring
      show ψ₀ (z0 x) ∈ _
      rw [h2]
      exact Submodule.sub_mem_sup (Ideal.subset_span ⟨x, rfl⟩) h1

  obtain ⟨φ₂, ⟨hφ₂C, hφ₂X, hφ₂cont⟩, -⟩ := substitution_existsUnique i₂ (maximalIdeal D₂) y2 hy2m
  have hφ₂C' : ∀ c, φ₂ (MvPowerSeries.C c) = i₂ c := fun c => RingHom.congr_fun hφ₂C c
  have hφ₂m : ∀ g, MvPowerSeries.constantCoeff g = 0 → φ₂ g ∈ maximalIdeal D₂ := by
    intro g hg
    have h1 := hφ₂cont 1
    rw [pow_one, pow_one] at h1
    exact h1 (Ideal.mem_map_of_mem _ (mem_seriesMaximalIdeal.2 hg))

  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ((B0ᶜ : Set ιB) ⊕ Fin e) := ⟨_, rfl⟩
  obtain ⟨eσ⟩ : Nonempty (Fin r ≃ (B0ᶜ : Set ιB) ⊕ Fin e) :=
    ⟨(Fintype.equivFinOfCardEq hr.symm).symm⟩
  have : IsLocalHom (Ideal.Quotient.mk ((maximalIdeal D₁).map θ)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hεbij : Function.Bijective (ResidueField.map (Ideal.Quotient.mk ((maximalIdeal D₁).map θ))) := by
    refine ⟨(ResidueField.map _).injective, fun c => ?_⟩
    obtain ⟨x, rfl⟩ := residue_surjective c
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨residue D₂ y, ResidueField.map_residue _ y⟩
  obtain ⟨εe, hεe⟩ : ∃ εe : ResidueField D₂ ≃+* ResidueField (D₂ ⧸ ((maximalIdeal D₁).map θ)),
      εe = RingEquiv.ofBijective _ hεbij := ⟨_, rfl⟩
  obtain ⟨cS, hcSdef⟩ : ∃ cS : ResidueField (D₂ ⧸ ((maximalIdeal D₁).map θ)) →+* D₂ ⧸ ((maximalIdeal D₁).map θ),
      cS = ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp i₂).comp εe.symm.toRingHom := ⟨_, rfl⟩
  have hcS : ∀ c, residue (D₂ ⧸ ((maximalIdeal D₁).map θ)) (cS c) = c := by
    intro c
    rw [hcSdef, RingHom.comp_apply, RingHom.comp_apply, ← ResidueField.map_residue, hi₂res]
    conv_rhs => rw [← εe.apply_symm_apply c]
    rw [hεe]
    rfl
  obtain ⟨t, htdef⟩ : ∃ t : Fin r → D₂ ⧸ ((maximalIdeal D₁).map θ),
      t = (fun x => Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (y2 (Sum.inr x))) ∘ eσ := ⟨_, rfl⟩
  have ht : ∀ i, t i ∈ maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) := by
    intro i
    rw [htdef, hmaxS]
    exact Ideal.mem_map_of_mem _ (hy2m _)
  have hspanT : Ideal.span (Set.range t) = maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) := by
    rw [htdef, eσ.surjective.range_comp, hspanY]
  obtain ⟨ΦS, ⟨hΦSC, hΦSX, -⟩, hΦSuniq⟩ := substitution_existsUnique cS (maximalIdeal _) t ht
  have hdimr : ringKrullDim (D₂ ⧸ ((maximalIdeal D₁).map θ)) = (r : WithBot ℕ∞) := by
    rw [hr]
    exact hdimS
  have hbij := cohen_bijective cS hcS hdimr t hspanT ΦS hΦSC hΦSX

  obtain ⟨lam, ⟨hlamC, hlamX, hlamcont⟩, -⟩ := substitution_existsUnique
    ((MvPowerSeries.C : ResidueField D₂ →+* MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)).comp εe.symm.toRingHom)
    (Ideal.span (Set.range (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂))))
    (fun i => MvPowerSeries.X (Sum.inr (eσ i))) (fun i => Ideal.subset_span ⟨_, rfl⟩)
  have hspanmap : (Ideal.span (Set.range (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)))).map
      ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂) ≤ maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [RingHom.comp_apply, hφ₂X, SetLike.mem_coe, hmaxS]
    exact Ideal.mem_map_of_mem _ (hy2m v)
  have hψlam : ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂).comp lam = ΦS := by
    refine hΦSuniq _ ⟨?_, fun i => ?_, fun N => ?_⟩
    · refine RingHom.ext fun c => ?_
      rw [hcSdef]
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply lam MvPowerSeries.C, hlamC]
      simp only [RingHom.comp_apply]
      rw [hφ₂C']
    · rw [RingHom.comp_apply, hlamX, RingHom.comp_apply, hφ₂X, htdef]
      rfl
    · calc (seriesMaximalIdeal _ _ ^ N).map (((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂).comp lam)
          = ((seriesMaximalIdeal _ _ ^ N).map lam).map ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂) := by
            rw [Ideal.map_map]
        _ ≤ ((Ideal.span (Set.range (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)))) ^ N).map
            ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂) := Ideal.map_mono (hlamcont N)
        _ = ((Ideal.span (Set.range (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)))).map
            ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂)) ^ N := Ideal.map_pow _ _ _
        _ ≤ maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) ^ N := Ideal.pow_right_mono hspanmap N
  have hψsurj : Function.Surjective ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂) := fun y => by
    obtain ⟨x, hx⟩ := hbij.2 y
    exact ⟨lam x, by rw [← hx, ← hψlam]; rfl⟩
  have honto : ∀ y : D₂, ∃ v, y - φ₂ v ∈ ((maximalIdeal D₁).map θ) := fun y => by
    obtain ⟨v, hv⟩ := hψsurj (Ideal.Quotient.mk ((maximalIdeal D₁).map θ) y)
    exact ⟨v, Ideal.Quotient.eq.1 hv.symm⟩
  have hmax : maximalIdeal D₂ ≤
      ((maximalIdeal D₁).map θ) ⊔ Ideal.span (Set.range fun v => φ₂ (MvPowerSeries.X v)) := by
    intro y hy
    have h1 : Ideal.Quotient.mk ((maximalIdeal D₁).map θ) y ∈ maximalIdeal (D₂ ⧸ ((maximalIdeal D₁).map θ)) := by
      rw [hmaxS]
      exact Ideal.mem_map_of_mem _ hy
    rw [← hspanY] at h1
    have h2 : Ideal.span (Set.range fun x : (B0ᶜ : Set ιB) ⊕ Fin e =>
        Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (y2 (Sum.inr x))) ≤
        (Ideal.span (Set.range fun v => φ₂ (MvPowerSeries.X v))).map (Ideal.Quotient.mk ((maximalIdeal D₁).map θ)) := by
      rw [Ideal.span_le]
      rintro _ ⟨x, rfl⟩
      show Ideal.Quotient.mk _ (y2 (Sum.inr x)) ∈ _
      rw [← hφ₂X]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)
    have h3 := h2 h1
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm] at h3
    exact h3

  obtain ⟨T, hT⟩ := exists_isTaylorMap (p := p) hβ (B0ᶜ : Set ιB)
    (fun i => (Sum.inr (Sum.inl i) : Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)))
  obtain ⟨θ₀, ⟨hθ₀C, hθ₀X, hθ₀cont⟩, -⟩ := substitution_existsUnique
    ((MvPowerSeries.map j).comp T) (Ideal.span (Set.range (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂))))
    (fun k => MvPowerSeries.X (Sum.inl k)) (fun k => Ideal.subset_span ⟨_, rfl⟩)
  have hθ₀C' : ∀ c, θ₀ (MvPowerSeries.C c) = MvPowerSeries.map j (T c) := fun c =>
    RingHom.congr_fun hθ₀C c
  have hTay : IsTayMap p j (fun i => residue D₁ (ι₁ (b i))) (B0ᶜ : Set ιB) θ₀ := by
    refine ⟨hβ, ?_, hθ₀X, ⟨T, hT, hθ₀C'⟩⟩
    obtain ⟨e', he'⟩ : ∃ e' : B0 ≃ {i // i ∉ (B0ᶜ : Set ιB)}, ∀ k, (e' k : ιB) = k :=
      ⟨Equiv.subtypeEquivRight fun i => by simp, fun k => rfl⟩
    refine IsPIndependent.comp_equiv e' ?_
    have h : ((fun i : {i // i ∉ (B0ᶜ : Set ιB)} => j (residue D₁ (ι₁ (b i)))) ∘ e') =
        fun k : B0 => f k := by
      funext k
      simp only [Function.comp_apply, he', hfdef]
    rw [h]
    exact hB0ind

  have : CharP (MvPowerSeries (Fin n) (ResidueField D₂)) p := TaylorConstruction.charP p
  obtain ⟨ε₀, ⟨hε₀C, hε₀X, hε₀cont⟩, -⟩ := substitution_existsUnique
    (MvPowerSeries.C : ResidueField D₂ →+* MvPowerSeries (Fin n) (ResidueField D₂))
    (Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) (ResidueField D₂))))
    (Sum.elim MvPowerSeries.X 0 : Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e) →
      MvPowerSeries (Fin n) (ResidueField D₂)) (by
      rintro (k | v)
      · exact Ideal.subset_span ⟨k, rfl⟩
      · exact zero_mem _)
  have hε₀C' : ∀ c, ε₀ (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => RingHom.congr_fun hε₀C c
  have hspanmax : Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n)
      (ResidueField D₂))) = maximalIdeal (MvPowerSeries (Fin n) (ResidueField D₂)) :=
    (PowerSeriesComplete.maximalIdeal_eq_span n).symm
  have hε₀T : ∀ c, ε₀ (MvPowerSeries.map j (T c)) = MvPowerSeries.C (j c) := by
    have h := eq_of_residue_comp_eq (D := MvPowerSeries (Fin n) (ResidueField D₂)) hβ
      (φ := ε₀.comp ((MvPowerSeries.map j).comp T)) (ψ := MvPowerSeries.C.comp j) ?_ ?_
    · exact fun c => RingHom.congr_fun h c
    · refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply]
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← hspanmax]
      have h1 := baseChangePatched_sub_C_mem ε₀ _ (baseChangePatched_mem_of_cont hε₀cont)
        (MvPowerSeries.map j (T c))
      rwa [hε₀C', MvPowerSeries.constantCoeff_map, hT.constantCoeff_apply] at h1
    · intro i
      simp only [RingHom.comp_apply]
      by_cases hi : i ∈ (B0ᶜ : Set ιB)
      · rw [hT.apply_of_mem i hi, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, map_add,
          hε₀C', hε₀X]
        simp
      · rw [hT.apply_of_not_mem i hi, MvPowerSeries.map_C, hε₀C']
  have hε₀θ₀ : ε₀.comp θ₀ = MvPowerSeries.map j := by
    refine baseChangePatched_hom_ext (Ideal.span (Set.range (MvPowerSeries.X : Fin n →
      MvPowerSeries (Fin n) (ResidueField D₂)))) (fun c => ?_) (fun k => ?_) (fun k => ?_)
      (fun h hh => ?_) (fun h hh => ?_)
    · rw [RingHom.comp_apply, hθ₀C', hε₀T, MvPowerSeries.map_C]
    · rw [RingHom.comp_apply, hθ₀X, hε₀X, Sum.elim_inl, MvPowerSeries.map_X]
    · rw [RingHom.comp_apply, hθ₀X, hε₀X, Sum.elim_inl]
      exact Ideal.subset_span ⟨k, rfl⟩
    · rw [RingHom.comp_apply]
      refine baseChangePatched_map_span_X_le ε₀ _ (fun v => ?_)
        (Ideal.mem_map_of_mem _ (baseChangePatched_mem_of_cont hθ₀cont h hh))
      rw [hε₀X]
      rcases v with k | v
      · exact Ideal.subset_span ⟨k, rfl⟩
      · exact zero_mem _
    · rw [hspanmax]
      refine baseChangePatched_mem_maximalIdeal ?_
      rw [MvPowerSeries.constantCoeff_map, hh, map_zero]
  have hθ₀inj : Function.Injective θ₀ := by
    intro x y hxy
    have h1 := congrArg ε₀ hxy
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hε₀θ₀] at h1
    ext μ
    have h2 := congrArg (MvPowerSeries.coeff μ) h1
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at h2
    exact j.injective h2

  have hφ₁m : ∀ h, MvPowerSeries.constantCoeff h = 0 → φ₁ h ∈ maximalIdeal D₁ := fun h hh =>
    map_nonunit φ₁ _ (baseChangePatched_mem_maximalIdeal hh)
  have hφ₂res : ∀ v, residue D₂ (φ₂ v) = MvPowerSeries.constantCoeff v := by
    intro v
    have h1 := baseChangePatched_sub_C_mem φ₂ _ hφ₂m v
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, hφ₂C', hi₂res] at h1
    exact h1
  have hcompC : ∀ c, φ₂ (θ₀ (MvPowerSeries.C c)) = θ (φ₁ (MvPowerSeries.C c)) := by
    have h := eq_of_residue_comp_eq (D := D₂) hβ
      (φ := φ₂.comp ((MvPowerSeries.map j).comp T)) (ψ := θ.comp (φ₁.comp MvPowerSeries.C)) ?_ ?_
    · intro c
      rw [hθ₀C']
      exact RingHom.congr_fun h c
    · refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply]
      rw [hφ₂res, MvPowerSeries.constantCoeff_map, hT.constantCoeff_apply, ← hj,
        hφ₁.isProjection.residue_apply_C]
    · intro i
      simp only [RingHom.comp_apply]
      rw [hφ₁b]
      by_cases hi : i ∈ (B0ᶜ : Set ιB)
      · rw [hT.apply_of_mem i hi, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, map_add,
          hφ₂C', hφ₂X, hy2]
        simp only [Sum.elim_inr, Sum.elim_inl]
        rw [hU]
        have hfi : f i = j (residue D₁ (ι₁ (b i))) := by rw [hfdef]
        rw [← hfi]
        ring
      · rw [hT.apply_of_not_mem i hi, MvPowerSeries.map_C, hφ₂C']
        have hfi : j (residue D₁ (ι₁ (b i))) = f i := by rw [hfdef]
        rw [hfi]
        have hiB : i ∈ B0 := by simpa using hi
        exact hi₂f ⟨i, hiB⟩
  have hcomp : φ₂.comp θ₀ = θ.comp φ₁ := by
    refine baseChangePatched_hom_ext (maximalIdeal D₂) (fun c => hcompC c) (fun k => ?_) (fun k => ?_)
      (fun h hh => ?_) (fun h hh => ?_)
    · rw [RingHom.comp_apply, hθ₀X, hφ₂X, hy2, Sum.elim_inl, RingHom.comp_apply]
    · rw [RingHom.comp_apply, hθ₀X, hφ₂X]
      exact hy2m _
    · rw [RingHom.comp_apply]
      exact baseChangePatched_map_span_X_le φ₂ _ (fun v => by rw [hφ₂X]; exact hy2m v)
        (Ideal.mem_map_of_mem _ (baseChangePatched_mem_of_cont hθ₀cont h hh))
    · rw [RingHom.comp_apply]
      exact hθm (Ideal.mem_map_of_mem θ (hφ₁m h hh))

  have hker : ∀ v, φ₂ v ∈ ((maximalIdeal D₁).map θ) →
      v ∈ Ideal.span (Set.range fun k => θ₀ (MvPowerSeries.X k)) := by
    have hK : (Set.range fun k => θ₀ (MvPowerSeries.X k)) =
        Set.range fun k : Fin n => (MvPowerSeries.X (Sum.inl k) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂))) := by
      simp only [hθ₀X]
    rw [hK]
    have hXm : ∀ k : Fin n, (MvPowerSeries.X (Sum.inl k) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂))) ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) := fun k =>
      baseChangePatched_mem_maximalIdeal (MvPowerSeries.constantCoeff_X _)
    have : IsRegularLocalRing (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) := isRegularLocalRing_mvPowerSeries _ _
    obtain ⟨hKreg, hKdim⟩ := regularQuotient_of_independent
      (fun k : Fin n => (MvPowerSeries.X (Sum.inl k) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)))) hXm
      (fun a ha k => baseChangePatched_X_independent a ha k)
    have : IsRegularLocalRing ((MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) ⧸ Ideal.span (Set.range fun k : Fin n =>
        (MvPowerSeries.X (Sum.inl k) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂))))) := hKreg
    have hKdim' : ringKrullDim ((MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) ⧸ Ideal.span (Set.range fun k : Fin n =>
        (MvPowerSeries.X (Sum.inl k) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂))))) = (r : WithBot ℕ∞) := by
      rw [ringKrullDim_mvPowerSeries, Fintype.card_sum, Fintype.card_fin, ← hr] at hKdim
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hKdim ⊢
      have h1 : ((Submodule.spanFinrank (maximalIdeal ((MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) ⧸ Ideal.span (Set.range fun k : Fin n =>
          (MvPowerSeries.X (Sum.inl k) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂))))))) + n : ℕ) = n + r := by
        exact_mod_cast hKdim
      exact_mod_cast (by omega : Submodule.spanFinrank (maximalIdeal ((MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) ⧸ Ideal.span
        (Set.range fun k : Fin n => (MvPowerSeries.X (Sum.inl k) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)))))) = r)
    set K := Ideal.span (Set.range fun k : Fin n => (MvPowerSeries.X (Sum.inl k) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)))) with hKdef
    have hpK : ((p : ℕ) : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) ⧸ K) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk K), ← map_natCast (MvPowerSeries.C :
        ResidueField D₂ →+* (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂))), CharP.cast_eq_zero, map_zero, map_zero]
    have : CharP ((MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) ⧸ K) p := PBasisRegular.charP_of_cast_eq_zero hpK
    have : IsDomain ((MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) ⧸ K) := IsRegularLocalRing.isDomain_of_charP _ p
    have hKle : ∀ a ∈ K, ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂) a = 0 := by
      intro a ha
      have h1 : K ≤ RingHom.ker ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂) := by
        rw [hKdef, Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφ₂X, hy2, Sum.elim_inl,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hθφ₁X k
      exact h1 ha
    obtain ⟨ψbar, hψbar⟩ : ∃ ψbar : (MvPowerSeries (Fin n ⊕ ((B0ᶜ : Set ιB) ⊕ Fin e)) (ResidueField D₂)) ⧸ K →+* D₂ ⧸ ((maximalIdeal D₁).map θ),
        ψbar = Ideal.Quotient.lift K ((Ideal.Quotient.mk ((maximalIdeal D₁).map θ)).comp φ₂) hKle := ⟨_, rfl⟩
    have hψbarmk : ∀ v, ψbar (Ideal.Quotient.mk K v) = Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (φ₂ v) := by
      intro v
      rw [hψbar]
      rfl
    have hψbarsurj : Function.Surjective ψbar := by
      intro y
      obtain ⟨v, hv⟩ := hψsurj y
      exact ⟨Ideal.Quotient.mk K v, by rw [hψbarmk]; exact hv⟩
    have hinj : Function.Injective ψbar := by
      by_contra hni
      have hne : RingHom.ker ψbar ≠ ⊥ := fun h =>
        hni ((RingHom.injective_iff_ker_eq_bot ψbar).2 h)
      have hlt := ringKrullDim_quotient_lt (RingHom.ker ψbar) hne
        (by rw [hKdim']; exact WithBot.coe_lt_coe.2 (ENat.natCast_lt_top r))
      rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hψbarsurj), hdimr,
        hKdim'] at hlt
      exact lt_irrefl _ hlt
    intro v hv
    have h1 : ψbar (Ideal.Quotient.mk K v) = ψbar 0 := by
      rw [hψbarmk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hv
    exact Ideal.Quotient.eq_zero_iff_mem.1 (hinj h1)
  exact ⟨B0ᶜ, e, φ₂, θ₀, j, hsfin, hTay, hθ₀inj, hcomp, fun c => by rw [hφ₂C', hi₂res],
    fun v => by rw [hφ₂X]; exact hy2m v, honto, hker, hmax⟩

open scoped TensorProduct

theorem baseChangePatched_span {D₁ D₂ : Type*} [CommRing D₁] [IsLocalRing D₁]
    [CommRing D₂] [IsLocalRing D₂] [IsNoetherianRing D₂] (θ : D₁ →+* D₂) {n : ℕ}
    {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁} {N : ℕ}
    (hN : maximalIdeal D₁ ^ (N + 1) = projectionIdeal D₁ φ₁ * maximalIdeal D₁ ^ N)
    {σ : Type*} [Fintype σ] (φ₂ : MvPowerSeries σ (ResidueField D₂) →+* D₂)
    (θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+* MvPowerSeries σ (ResidueField D₂))
    (hcomp : φ₂.comp θ₀ = θ.comp φ₁)
    (hX : ∀ s, φ₂ (MvPowerSeries.X s) ∈ maximalIdeal D₂)
    (hθX : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ projectionIdeal D₂ φ₂)
    (honto : ∀ y : D₂, ∃ v, y - φ₂ v ∈ (maximalIdeal D₁).map θ)
    {r : ℕ} (e : Fin r → D₁)
    (he : ∀ d : D₁, ∃ c : Fin r → MvPowerSeries (Fin n) (ResidueField D₁), d = ∑ i, φ₁ (c i) * e i) :
    ∀ y : D₂, ∃ c : Fin r → MvPowerSeries σ (ResidueField D₂), y = ∑ i, φ₂ (c i) * θ (e i) := by
  classical
  let _ : Algebra (MvPowerSeries σ (ResidueField D₂)) D₂ := φ₂.toAlgebra
  set W : Submodule (MvPowerSeries σ (ResidueField D₂)) D₂ :=
    Submodule.span (MvPowerSeries σ (ResidueField D₂)) (Set.range (θ ∘ e)) with hWdef
  set M := (maximalIdeal D₁).map θ with hMdef
  have hsmul : ∀ (v : MvPowerSeries σ (ResidueField D₂)) (y : D₂), v • y = φ₂ v * y :=
    fun v y => by rw [Algebra.smul_def]; rfl
  have hθW : ∀ d, θ d ∈ W := by
    intro d
    obtain ⟨c, rfl⟩ := he d
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul, ← RingHom.comp_apply θ φ₁, ← hcomp, RingHom.comp_apply, ← hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hstep : ∀ k, ∀ y : D₂,
      y ∈ W ⊔ (M ^ k).restrictScalars (MvPowerSeries σ (ResidueField D₂)) := by
    intro k
    induction k with
    | zero => intro y; exact Submodule.mem_sup_right (by simp)
    | succ k ih =>
      intro y
      obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 (ih y)
      refine add_mem (Submodule.mem_sup_left hw) ?_
      have hz' : z ∈ Ideal.span (θ '' ((maximalIdeal D₁ ^ k : Ideal D₁) : Set D₁)) := by
        have : z ∈ M ^ k := hz
        rw [hMdef, ← Ideal.map_pow] at this
        exact this
      obtain ⟨l, f, g, hfg⟩ := Submodule.mem_span_set'.1 hz'
      rw [← hfg]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨a, ha, hga⟩ := (g i).2
      obtain ⟨v, hv⟩ := honto (f i)
      have hsplit : f i • (g i : D₂) = v • θ a + (f i - φ₂ v) * θ a := by
        rw [smul_eq_mul, hsmul, ← hga]
        ring
      rw [hsplit]
      refine add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ (hθW a)))
        (Submodule.mem_sup_right ?_)
      show (f i - φ₂ v) * θ a ∈ M ^ (k + 1)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hv (by rw [hMdef, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem θ ha)
  have hJm : projectionIdeal D₂ φ₂ ≤ maximalIdeal D₂ := by
    rw [projectionIdeal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact hX s
  have hMJ : M ^ (N + 1) ≤ projectionIdeal D₂ φ₂ := by
    rw [hMdef, ← Ideal.map_pow, hN, Ideal.map_mul]
    refine Ideal.mul_le_left.trans ?_
    rw [projectionIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hθX k
  set I : Ideal (MvPowerSeries σ (ResidueField D₂)) := Ideal.span (Set.range MvPowerSeries.X) with hIdef
  have hItop : I • (⊤ : Submodule (MvPowerSeries σ (ResidueField D₂)) D₂) =
      (projectionIdeal D₂ φ₂).restrictScalars (MvPowerSeries σ (ResidueField D₂)) := by
    rw [Ideal.smul_top_eq_map, hIdef, Ideal.map_span, ← Set.range_comp]
    rfl
  have hE : ⨅ N : ℕ, I ^ N • (⊤ : Submodule (MvPowerSeries σ (ResidueField D₂)) D₂) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hm : ∀ N : ℕ, x ∈ maximalIdeal D₂ ^ N := fun N => by
      have h := (Submodule.mem_iInf _).1 hx N
      rw [Ideal.smul_top_eq_map, Ideal.map_pow, hIdef, Ideal.map_span, ← Set.range_comp] at h
      exact Ideal.pow_right_mono hJm N h
    have hk := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal D₂)
      (maximalIdeal.isMaximal D₂).ne_top
    have hx' : x ∈ ⨅ N : ℕ, maximalIdeal D₂ ^ N := (Submodule.mem_iInf _).2 hm
    rw [hk] at hx'
    exact hx'
  have hspan : W ⊔ I • (⊤ : Submodule (MvPowerSeries σ (ResidueField D₂)) D₂) = ⊤ := by
    rw [hItop, eq_top_iff]
    intro y _
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 (hstep (N + 1) y)
    exact add_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right (hMJ hz))
  have hW := completeNakayama_span_eq_top I (Submodule.fg_span (Set.finite_range _)) hE
    (θ ∘ e) hspan
  intro y
  have hy : y ∈ W := by rw [hWdef, hW]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
  exact ⟨c, by rw [← hc]; simp [hsmul]⟩

private theorem baseChangePatched_flat_relation {O D : Type*} [CommRing O] [CommRing D] (ψ : O →+* D)
    (hflat : ψ.Flat) {l : ℕ} (a : Fin l → O) (x : Fin l → D) (h : ∑ i, ψ (a i) * x i = 0) :
    ∃ (k : ℕ) (c : Fin l → Fin k → O) (y : Fin k → D),
      (∀ i, x i = ∑ j, ψ (c i j) * y j) ∧ ∀ j, ∑ i, a i * c i j = 0 := by
  let _ : Algebra O D := ψ.toAlgebra
  have : Module.Flat O D := hflat
  have h' : ∑ i, a i • x i = 0 := h
  obtain ⟨k, c, y, hy, hc⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := O) (M := D) (f := a) (x := x) h'
  exact ⟨k, c, y, hy, hc⟩

theorem baseChangePatched_injective {O₁ D₁ D₂ V₁ V₂ : Type*} [CommRing O₁] [CommRing D₁]
    [IsLocalRing D₁] [CommRing D₂] [IsLocalRing D₂] [CommRing V₁] [CommRing V₂] [IsLocalRing V₂]
    [IsNoetherianRing V₂] [Algebra V₁ V₂] [Algebra V₁ D₁] [Algebra V₂ D₂] [Algebra V₁ D₂]
    [IsScalarTower V₁ V₂ D₂] [Module.Finite V₁ D₁]
    (ι₁ : O₁ →+* D₁) (I : Ideal O₁) (hI : I.map ι₁ = maximalIdeal D₁) (θ : D₁ →ₐ[V₁] D₂)
    (hflat : ((θ : D₁ →+* D₂).comp ι₁).Flat) (T : Ideal V₁)
    (hT1 : T.map (algebraMap V₁ D₁) ≤ maximalIdeal D₁)
    (hT2 : T.map (algebraMap V₁ V₂) ≤ maximalIdeal V₂) {N : ℕ}
    (hred : maximalIdeal D₁ ^ (N + 1) ≤ T.map (algebraMap V₁ D₁))
    (hres : ∀ d : D₁, ∃ v : V₁, d - algebraMap V₁ D₁ v ∈ maximalIdeal D₁)
    (hker : ∀ w : V₂, algebraMap V₂ D₂ w ∈ (maximalIdeal D₁).map θ →
      w ∈ T.map (algebraMap V₁ V₂))
    (hsurj : Function.Surjective
      (Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) θ (fun _ _ => Commute.all _ _))) :
    Function.Injective
      (Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) θ (fun _ _ => Commute.all _ _)) := by
  classical
  set Ψ := Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) θ (fun _ _ => Commute.all _ _) with hΨdef
  have hΨ : ∀ v d, Ψ (v ⊗ₜ[V₁] d) = algebraMap V₂ D₂ v * θ d := fun v d => by
    rw [hΨdef, Algebra.TensorProduct.lift_tmul]
    rfl
  let incR : D₁ →+* V₂ ⊗[V₁] D₁ :=
    (Algebra.TensorProduct.includeRight : D₁ →ₐ[V₁] V₂ ⊗[V₁] D₁).toRingHom
  have hincR : ∀ d, incR d = 1 ⊗ₜ d := fun d => rfl
  have hΨincR : ∀ d, Ψ (incR d) = θ d := fun d => by rw [hincR, hΨ, map_one, one_mul]
  have hcompE : (algebraMap V₂ (V₂ ⊗[V₁] D₁)).comp (algebraMap V₁ V₂) =
      incR.comp (algebraMap V₁ D₁) := by
    ext c
    rw [RingHom.comp_apply, RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self_apply, hincR, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      Algebra.algebraMap_eq_smul_one]
  set IE : Ideal (V₂ ⊗[V₁] D₁) := (maximalIdeal D₁).map incR with hIE
  have hG1 : ∀ z : V₂ ⊗[V₁] D₁, ∃ w : V₂, z - algebraMap V₂ _ w ∈ IE := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul v d =>
      obtain ⟨c, hc⟩ := hres d
      refine ⟨v * algebraMap V₁ V₂ c, ?_⟩
      have h1 : (v * algebraMap V₁ V₂ c) ⊗ₜ[V₁] (1 : D₁) = v ⊗ₜ[V₁] algebraMap V₁ D₁ c := by
        rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      have h2 : v ⊗ₜ[V₁] d - algebraMap V₂ (V₂ ⊗[V₁] D₁) (v * algebraMap V₁ V₂ c) =
          (v ⊗ₜ[V₁] (1 : D₁)) * incR (d - algebraMap V₁ D₁ c) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, h1, hincR,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub]
      rw [h2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hc)
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨w₁, hw₁⟩ := h₁
      obtain ⟨w₂, hw₂⟩ := h₂
      refine ⟨w₁ + w₂, ?_⟩
      have : z₁ + z₂ - algebraMap V₂ (V₂ ⊗[V₁] D₁) (w₁ + w₂) =
          (z₁ - algebraMap V₂ _ w₁) + (z₂ - algebraMap V₂ _ w₂) := by
        rw [map_add]
        ring
      rw [this]
      exact Ideal.add_mem _ hw₁ hw₂
  have hΨc : (Ψ : V₂ ⊗[V₁] D₁ →+* D₂).comp incR = (θ : D₁ →+* D₂) := RingHom.ext hΨincR
  have hIEmap : IE.map (Ψ : V₂ ⊗[V₁] D₁ →+* D₂) ≤ (maximalIdeal D₁).map θ := by
    rw [hIE, Ideal.map_map, hΨc]
    rfl
  have hTE : ∀ w ∈ T.map (algebraMap V₁ V₂), algebraMap V₂ (V₂ ⊗[V₁] D₁) w ∈ IE := by
    intro w hw
    have : (T.map (algebraMap V₁ V₂)).map (algebraMap V₂ (V₂ ⊗[V₁] D₁)) ≤ IE := by
      rw [Ideal.map_map, hcompE, ← Ideal.map_map, hIE]
      exact Ideal.map_mono hT1
    exact this (Ideal.mem_map_of_mem _ hw)
  have hG2 : RingHom.ker Ψ ≤ IE := by
    intro z hz
    obtain ⟨w, hw⟩ := hG1 z
    have h1 : Ψ (z - algebraMap V₂ _ w) ∈ (maximalIdeal D₁).map θ :=
      hIEmap (Ideal.mem_map_of_mem (Ψ : V₂ ⊗[V₁] D₁ →+* D₂) hw)
    rw [map_sub, RingHom.mem_ker.1 hz, zero_sub, Ideal.neg_mem_iff, AlgHom.commutes] at h1
    have h2 := hTE w (hker w h1)
    have : z = (z - algebraMap V₂ (V₂ ⊗[V₁] D₁) w) + algebraMap V₂ _ w := by ring
    rw [this]
    exact Ideal.add_mem _ hw h2
  have hIE' : IE = I.map (incR.comp ι₁) := by rw [hIE, ← hI, Ideal.map_map]
  have hF : RingHom.ker Ψ ⊓ IE ≤ IE * RingHom.ker Ψ := by
    rintro z ⟨hzK, hzI⟩
    rw [hIE'] at hzI
    obtain ⟨l, f, g, hfg⟩ := Submodule.mem_span_set'.1 hzI
    choose a ha hga using fun i => (g i).2
    have hsum : ∑ i, ((θ : D₁ →+* D₂).comp ι₁) (a i) * Ψ (f i) = 0 := by
      have h0 := RingHom.mem_ker.1 hzK
      rw [← hfg, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, map_mul, ← hga i, RingHom.comp_apply, RingHom.comp_apply, hΨincR, mul_comm]
      rfl
    obtain ⟨k, c, y, hy, hc⟩ := baseChangePatched_flat_relation _ hflat a (fun i => Ψ (f i)) hsum
    choose w hw using fun j => hsurj (y j)
    set kk : Fin l → V₂ ⊗[V₁] D₁ := fun i => f i - ∑ j, (incR.comp ι₁) (c i j) * w j with hkkdef
    have hkk : ∀ i, kk i ∈ RingHom.ker Ψ := by
      intro i
      rw [RingHom.mem_ker, hkkdef, map_sub, map_sum, hy i, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hw j, RingHom.comp_apply incR ι₁, hΨincR]
      rfl
    have hz : z = ∑ i, (incR.comp ι₁) (a i) * kk i := by
      rw [← hfg]
      simp only [hkkdef, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      have h0 : ∀ j, ∑ i, (incR.comp ι₁) (a i) * ((incR.comp ι₁) (c i j) * w j) = 0 := by
        intro j
        simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hc j, map_zero, zero_mul]
      simp only [h0, Finset.sum_const_zero, sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, ← hga i, mul_comm]
    rw [hz, hIE']
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (ha i)) (hkk i)
  have hK1 : RingHom.ker Ψ ≤ IE * RingHom.ker Ψ := fun z hz => hF ⟨hz, hG2 hz⟩
  have hKpow : ∀ m : ℕ, RingHom.ker Ψ ≤ IE ^ m * RingHom.ker Ψ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc RingHom.ker Ψ ≤ IE * RingHom.ker Ψ := hK1
        _ ≤ IE * (IE ^ m * RingHom.ker Ψ) := Ideal.mul_mono_right ih
        _ = IE ^ (m + 1) * RingHom.ker Ψ := by rw [← mul_assoc, pow_succ']
  have hIEN : IE ^ (N + 1) ≤ (maximalIdeal V₂).map (algebraMap V₂ (V₂ ⊗[V₁] D₁)) := by
    rw [hIE, ← Ideal.map_pow]
    calc ((maximalIdeal D₁) ^ (N + 1)).map incR ≤ (T.map (algebraMap V₁ D₁)).map incR :=
          Ideal.map_mono hred
      _ = (T.map (algebraMap V₁ V₂)).map (algebraMap V₂ (V₂ ⊗[V₁] D₁)) := by
          rw [Ideal.map_map, Ideal.map_map, hcompE]
      _ ≤ _ := Ideal.map_mono hT2
  set K' : Submodule V₂ (V₂ ⊗[V₁] D₁) := (RingHom.ker Ψ).restrictScalars V₂ with hK'def
  have hmk : ∀ a ∈ (maximalIdeal V₂).map (algebraMap V₂ (V₂ ⊗[V₁] D₁)),
      ∀ k ∈ RingHom.ker Ψ, a * k ∈ maximalIdeal V₂ • K' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      intro k hk
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem_smul hv hk
    | zero => intro k _; rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => intro k hk; rw [add_mul]; exact add_mem (hx k hk) (hy k hk)
    | smul e x _ hx =>
      intro k hk
      rw [smul_eq_mul, mul_comm e x, mul_assoc]
      exact hx _ (Ideal.mul_mem_left _ e hk)
  have hK'le : K' ≤ maximalIdeal V₂ • K' := by
    intro z hz
    have h1 : z ∈ IE ^ (N + 1) * RingHom.ker Ψ := hKpow (N + 1) hz
    exact Submodule.mul_induction_on h1 (fun a ha k hk => hmk a (hIEN ha) k hk)
      (fun _ _ hx hy => add_mem hx hy)
  have : IsNoetherian V₂ (V₂ ⊗[V₁] D₁) := isNoetherian_of_isNoetherianRing_of_finite _ _
  have hK'0 : K' = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal V₂) K'
    (IsNoetherian.noetherian K') hK'le (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  rw [injective_iff_map_eq_zero]
  intro z hz
  have : z ∈ K' := RingHom.mem_ker.2 hz
  rw [hK'0] at this
  exact this

end LocalInvariant

end LargeCharacteristic

end
