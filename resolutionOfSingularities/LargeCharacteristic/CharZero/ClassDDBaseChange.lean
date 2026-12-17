import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.ClassDDIndependence
import LargeCharacteristic.CharZero.MonicSystemAnyField
import LargeCharacteristic.CharZero.MonicSystemUnique
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.LocalInvariant.BaseChangeFS

noncomputable section

universe u

open IsLocalRing
open scoped ENNReal

namespace LargeCharacteristic.CharZero

section CompletionIso

variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] {f : A →+* B}

private def classDDBaseChange_lvl (hf : LocalInvariant.IsLocalCompletion f) (n : ℕ) :
    A ⧸ maximalIdeal A ^ n ≃+* B ⧸ maximalIdeal B ^ n :=
  RingEquiv.ofBijective (Ideal.quotientMap _ f (hf.comap_pow n).ge)
    ⟨Ideal.quotientMap_injective' (hf.comap_pow n).le, fun y => by
      obtain ⟨a, ha⟩ := hf.surjective_mod_pow n y
      exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.quotientMap_mk]; exact ha⟩⟩

private theorem classDDBaseChange_lvl_mk (hf : LocalInvariant.IsLocalCompletion f) (n : ℕ) (a : A) :
    classDDBaseChange_lvl hf n (Ideal.Quotient.mk (maximalIdeal A ^ n) a) =
      Ideal.Quotient.mk (maximalIdeal B ^ n) (f a) :=
  rfl

private theorem classDDBaseChange_lvl_symm_mk (hf : LocalInvariant.IsLocalCompletion f) (n : ℕ)
    (a : A) : (classDDBaseChange_lvl hf n).symm (Ideal.Quotient.mk (maximalIdeal B ^ n) (f a)) =
      Ideal.Quotient.mk (maximalIdeal A ^ n) a := by
  rw [RingEquiv.symm_apply_eq, classDDBaseChange_lvl_mk hf]

private theorem classDDBaseChange_factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hle : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h := SModEq.sub_mem.1 (s.2 hle)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  rw [← neg_sub]
  exact neg_mem h

private theorem classDDBaseChange_inv_compat (hf : LocalInvariant.IsLocalCompletion f) {m n : ℕ}
    (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal A) hle).comp
        (((classDDBaseChange_lvl hf n).symm : B ⧸ maximalIdeal B ^ n →+* _).comp
          (Ideal.Quotient.mk _)) =
      ((classDDBaseChange_lvl hf m).symm : B ⧸ maximalIdeal B ^ m →+* _).comp
        (Ideal.Quotient.mk _) := by
  refine RingHom.ext fun b => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((classDDBaseChange_lvl hf n).symm (Ideal.Quotient.mk _ b))
  have hb : Ideal.Quotient.mk (maximalIdeal B ^ n) (f a) = Ideal.Quotient.mk _ b := by
    rw [← classDDBaseChange_lvl_mk hf, ha, RingEquiv.apply_symm_apply]
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [← ha, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, RingEquiv.eq_symm_apply,
    classDDBaseChange_lvl_mk hf]
  have := congrArg (Ideal.Quotient.factorPow (maximalIdeal B) hle) hb
  rwa [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at this

private def classDDBaseChange_inv (hf : LocalInvariant.IsLocalCompletion f) :
    B →+* AdicCompletion (maximalIdeal A) A :=
  AdicCompletion.liftRingHom (maximalIdeal A)
    (fun n => ((classDDBaseChange_lvl hf n).symm : B ⧸ maximalIdeal B ^ n →+* _).comp
      (Ideal.Quotient.mk _))
    (classDDBaseChange_inv_compat hf)

private theorem classDDBaseChange_evalₐ_inv (hf : LocalInvariant.IsLocalCompletion f) (n : ℕ)
    (b : B) : AdicCompletion.evalₐ (maximalIdeal A) n (classDDBaseChange_inv hf b) =
      (classDDBaseChange_lvl hf n).symm (Ideal.Quotient.mk _ b) :=
  AdicCompletion.evalₐ_liftRingHom (maximalIdeal A) _ (classDDBaseChange_inv_compat hf) n b

private theorem classDDBaseChange_exists_equiv (hf : LocalInvariant.IsLocalCompletion f) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* B,
      ∀ a, e (algebraMap A (AdicCompletion (maximalIdeal A) A) a) = f a := by
  have := hf.isAdicComplete
  let Φ : AdicCompletion (maximalIdeal A) A →+* B :=
    IsAdicComplete.liftRingHom (maximalIdeal B)
      (fun n => ((classDDBaseChange_lvl hf n) : A ⧸ maximalIdeal A ^ n →+* _).comp
        (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom)
      (by
        intro m n hle
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← classDDBaseChange_factorPow_evalₐ _ hle x]
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
          (AdicCompletion.evalₐ (maximalIdeal A) n x)
        rw [← ha, classDDBaseChange_lvl_mk hf, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
          Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, classDDBaseChange_lvl_mk hf])
  have hΦ : ∀ n x, Ideal.Quotient.mk (maximalIdeal B ^ n) (Φ x) =
      classDDBaseChange_lvl hf n (AdicCompletion.evalₐ (maximalIdeal A) n x) := fun n x => by
    exact IsAdicComplete.mk_liftRingHom _ _ _ n x
  have h1 : ∀ x, classDDBaseChange_inv hf (Φ x) = x := fun x =>
    AdicCompletion.ext_evalₐ fun n => by
      rw [classDDBaseChange_evalₐ_inv, hΦ, RingEquiv.symm_apply_apply]
  have h2 : ∀ b, Φ (classDDBaseChange_inv hf b) = b := fun b => by
    rw [← sub_eq_zero]
    refine IsHausdorff.haus hf.isAdicComplete.toIsHausdorff _ fun n => ?_
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      hΦ, classDDBaseChange_evalₐ_inv, RingEquiv.apply_symm_apply, sub_self]
  refine ⟨RingEquiv.ofRingHom Φ (classDDBaseChange_inv hf) (RingHom.ext h2) (RingHom.ext h1),
    fun a => ?_⟩
  show Φ _ = _
  rw [← h2 (f a)]
  congr 1
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [classDDBaseChange_evalₐ_inv, classDDBaseChange_lvl_symm_mk, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of]

end CompletionIso

section Series

variable {σ k : Type*} [Field k]

private theorem classDDBaseChange_mem_maximalIdeal {g : MvPowerSeries σ k}
    (hg : MvPowerSeries.constantCoeff g = 0) : g ∈ maximalIdeal (MvPowerSeries σ k) := by
  rw [← seriesMaximalIdeal_eq]
  exact mem_seriesMaximalIdeal.2 hg

private theorem classDDBaseChange_coeff_single_eq_zero [Fintype σ] {g : MvPowerSeries σ k}
    (hg : g ∈ maximalIdeal (MvPowerSeries σ k) ^ 2) (v : σ) :
    MvPowerSeries.coeff (Finsupp.single v 1) g = 0 := by
  rw [← seriesMaximalIdeal_eq, ← le_seriesOrder_iff_mem_pow] at hg
  apply MvPowerSeries.coeff_of_lt_order
  rw [Finsupp.degree_single]
  exact lt_of_lt_of_le (by norm_cast) hg

private theorem classDDBaseChange_X_independent {τ : Type*} [Fintype σ] [Fintype τ]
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
      (classDDBaseChange_mem_maximalIdeal (by simp))
      (classDDBaseChange_mem_maximalIdeal (by simp))
  have h3 : ∑ i, MvPowerSeries.C (MvPowerSeries.constantCoeff (a i)) *
      MvPowerSeries.X (Sum.inl i) ∈ maximalIdeal (MvPowerSeries (σ ⊕ τ) k) ^ 2 := by
    have h4 := sub_mem ha h2
    rwa [hsplit, add_sub_cancel_right] at h4
  have h5 := classDDBaseChange_coeff_single_eq_zero h3 (Sum.inl i)
  rw [map_sum] at h5
  simp only [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_X, Sum.inl.injEq,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h5
  exact classDDBaseChange_mem_maximalIdeal h5

private theorem classDDBaseChange_extendVar_eq_rename [Fintype σ] (v : MvPowerSeries σ k) :
    LargeCharacteristic.extendVar σ k v = MvPowerSeries.rename (Option.some : σ → Option σ) v := by
  rw [MvPowerSeries.rename_eq_subst, LargeCharacteristic.extendVar, MvPowerSeries.coe_substAlgHom]
  rfl

private theorem classDDBaseChange_rename_congr {τ : Type*} (f₁ f₂ : σ → τ)
    [Filter.TendstoCofinite f₁] [Filter.TendstoCofinite f₂] (h : f₁ = f₂) (v : MvPowerSeries σ k) :
    MvPowerSeries.rename f₁ v = MvPowerSeries.rename f₂ v := by
  subst h
  rfl

end Series

section BaseChange

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [IsLocalRing O₁] [IsNoetherianRing O₁] [CommRing O₂]
  [IsLocalRing O₂] [IsNoetherianRing O₂] [CommRing D₁] [IsLocalRing D₁] [CommRing D₂]
  [IsLocalRing D₂] [CharZero (ResidueField D₁)] [CharZero (ResidueField D₂)] {N : ℕ} [NeZero N]

private theorem classDDBaseChange_map_span_sup {V₁ V₂ : Type*} [CommRing V₁] [CommRing V₂]
    {ι : Type*} (θ : D₁ →+* D₂) (φ₁ : V₁ →+* D₁) (φ₂ : V₂ →+* D₂) (θ₀ : V₁ →+* V₂)
    (hcomp : φ₂.comp θ₀ = θ.comp φ₁) (x : ι → D₁) (c : ι → V₁) (I : Ideal V₁) :
    Ideal.span (Set.range fun i => (θ ∘ x) i - φ₂ (θ₀ (c i))) ⊔ (I.map θ₀).map φ₂ =
      (Ideal.span (Set.range fun i => x i - φ₁ (c i)) ⊔ I.map φ₁).map θ := by
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_map, Ideal.map_map, hcomp, ← Set.range_comp]
  congr 3
  funext i
  have h : φ₂ (θ₀ (c i)) = θ (φ₁ (c i)) := by
    rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply]
  simp [h, map_sub]

private theorem classDDBaseChange_io_eq (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) (g : Gauge N)
    (hg : GoodLarge g) (hdim₁ : ringKrullDim D₁ < N) (hdim₂ : ringKrullDim D₂ < N)
    (θ : D₁ →+* D₂) {n : ℕ} {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁}
    (hφ₁ : IsReductionProjection D₁ φ₁) {σ : Type*} [Fintype σ]
    {φ₂ : MvPowerSeries σ (ResidueField D₂) →+* D₂} (hφ₂ : IsReductionProjection D₂ φ₂)
    (θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+* MvPowerSeries σ (ResidueField D₂))
    (hcomp : φ₂.comp θ₀ = θ.comp φ₁)
    (htr : ∀ (m : ℕ) (x : Fin m → D₁)
      (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D₁)) (Fin m)),
      Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem D₁ φ₁ x f →
        Function.Surjective (MvPolynomial.eval₂Hom φ₂ (θ ∘ x)) ∧
          IsCharacteristicSystem D₂ φ₂ (θ ∘ x) (f.map θ₀))
    (hopt : ∀ (m : ℕ) (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D₁)) (Fin m))
      (c : Fin m → MvPowerSeries (Fin n) (ResidueField D₁)) (C : Centre (Fin n) (ResidueField D₁)),
      f.IsOptimal g c C → (f.map θ₀).inv g = f.inv g ∧
        ∃ C' : Centre σ (ResidueField D₂), (∀ a, C'.ideal a = (C.ideal a).map θ₀) ∧
          (f.map θ₀).IsOptimal g (fun i => θ₀ (c i)) C') :
    ClassDD.io D₂ g = ClassDD.io D₁ g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a = (ClassDD.dIdeal D₁ g a).map θ) ∧
      ClassDD.pStar D₂ g = (ClassDD.pStar D₁ g).map θ := by
  classical
  obtain ⟨m, x, hx⟩ := LocalInvariant.exists_surjective_eval₂Hom hφ₁.isProjection
  obtain ⟨f, hf⟩ := LocalInvariant.exists_isCharacteristicSystem hφ₁.isProjection x
  obtain ⟨hx₂, hf₂⟩ := htr m x f hx hf
  have hcard₁ : Fintype.card (Fin n) ≤ N :=
    (LocalInvariant.card_lt_of_isProjection hD₁ hφ₁.isProjection hdim₁).le
  have hinv₁ := CharZero.ClassDD.inv_eq_inv hD₁ g hg hdim₁ hφ₁ hx hf
  have hinv₂ := CharZero.ClassDD.inv_eq_inv hD₂ g hg hdim₂ hφ₂ hx₂ hf₂
  have hmu : ClassDD.mu D₂ = ClassDD.mu D₁ := by
    rw [← ClassDD.projectionRank_eq_mu hD₂ hφ₂, ← ClassDD.projectionRank_eq_mu hD₁ hφ₁,
      ← hf.deg_eq, ← hf₂.deg_eq, MonicSystem.map_deg]
  have hne : f.inv g ≠ ⊤ := by rw [← hinv₁]; exact CharZero.ClassDD.inv_ne_top hD₁ g hg hdim₁
  obtain ⟨c, C, hJ⟩ := CharZero.MonicSystem.exists_isOptimal f g hg hcard₁ hne
  obtain ⟨hinv, C', hI, hJ'⟩ := hopt m f c C hJ
  refine ⟨?_, fun a ha ha1 => ?_, ?_⟩
  · simp only [ClassDD.io, hmu, hinv₁, hinv₂, hinv]
  · rw [CharZero.ClassDD.dIdeal_eq hD₂ g hg hdim₂ hφ₂ hx₂ hf₂ hJ' ha ha1,
      CharZero.ClassDD.dIdeal_eq hD₁ g hg hdim₁ hφ₁ hx hf hJ ha ha1, hI]
    exact classDDBaseChange_map_span_sup θ φ₁ φ₂ θ₀ hcomp x c (C.ideal a)
  · rw [CharZero.ClassDD.pStar_eq hD₂ g hg hdim₂ hφ₂ hx₂ hf₂ hJ',
      CharZero.ClassDD.pStar_eq hD₁ g hg hdim₁ hφ₁ hx hf hJ,
      LocalInvariant.plusIdeal_eq_map C C' θ₀ hI]
    exact classDDBaseChange_map_span_sup θ φ₁ φ₂ θ₀ hcomp x c C.plusIdeal

private theorem classDDBaseChange_isOptimal_rename {k : Type u} [Field k] [CharZero k] {σ : Type*}
    [Fintype σ] (g : Gauge N) (hg : GoodLarge g) {m : ℕ} :
    ∀ e : ℕ, Fintype.card σ + e ≤ N →
      ∀ (f : MonicSystem (MvPowerSeries σ k) (Fin m)) (c : Fin m → MvPowerSeries σ k)
        (C : Centre σ k), f.IsOptimal g c C →
        (f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom).inv g = f.inv g ∧
        ∃ C' : Centre (σ ⊕ Fin e) k,
          (∀ a, C'.ideal a =
            (C.ideal a).map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom) ∧
          (f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom).IsOptimal g
            (fun i => MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e) (c i)) C'
  | 0, _, f, c, C, h => by
    let α : MvPowerSeries σ k ≃+* MvPowerSeries (σ ⊕ Fin 0) k :=
      (MvPowerSeries.renameEquiv k (Equiv.sumEmpty σ (Fin 0)).symm).toRingEquiv
    obtain ⟨C', hopt', hI⟩ := MonicSystem.IsOptimal.map_ringEquiv f α (Equiv.sumEmpty σ (Fin 0)).symm g h
    have hinv := MonicSystem.inv_map_ringEquiv f α (Equiv.sumEmpty σ (Fin 0)).symm g
    exact ⟨hinv, C', hI, hopt'⟩
  | e + 1, hN, f, c, C, h => by
    obtain ⟨hinv, C₁, hI₁, h₁⟩ := classDDBaseChange_isOptimal_rename g hg e (by omega) f c C h
    have hc : Fintype.card (σ ⊕ Fin e) ≤ N := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    have hc₁ : Fintype.card (σ ⊕ Fin e) + 1 ≤ N := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    obtain ⟨C₂, -, -, hI₂, h₂⟩ := CharZero.MonicSystem.IsOptimal.extendVar
      (f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom) g hg hc hc₁ h₁
    have hinv₂ := CharZero.MonicSystem.inv_extendVar
      (f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom) g hg hc hc₁
    let q : Option (σ ⊕ Fin e) ≃ σ ⊕ Fin (e + 1) :=
      (Equiv.optionEquivSumPUnit (σ ⊕ Fin e)).trans ((Equiv.sumAssoc σ (Fin e) Unit).trans
        (Equiv.sumCongr (Equiv.refl σ)
          ((Equiv.sumCongr (Equiv.refl (Fin e)) finOneEquiv.symm).trans finSumFinEquiv)))
    have hq : ∀ s, q (some (Sum.inl s)) = Sum.inl s := fun s => by simp [q]
    let α : MvPowerSeries (Option (σ ⊕ Fin e)) k ≃+* MvPowerSeries (σ ⊕ Fin (e + 1)) k :=
      (MvPowerSeries.renameEquiv k q).toRingEquiv
    obtain ⟨C₃, h₃, hI₃⟩ := MonicSystem.IsOptimal.map_ringEquiv _ α q g h₂
    have hinv₃ := MonicSystem.inv_map_ringEquiv
      ((f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom).map
        (LargeCharacteristic.extendVar (σ ⊕ Fin e) k).toRingHom) α q g
    have hpt : ∀ v : MvPowerSeries σ k, α (LargeCharacteristic.extendVar (σ ⊕ Fin e) k
        (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e) v)) =
          MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin (e + 1)) v := fun v => by
      show MvPowerSeries.rename q _ = _
      rw [classDDBaseChange_extendVar_eq_rename, MvPowerSeries.rename_rename,
        MvPowerSeries.rename_rename]
      exact classDDBaseChange_rename_congr _ _ (funext hq) v
    have hhom : (α.toRingHom.comp (LargeCharacteristic.extendVar (σ ⊕ Fin e) k).toRingHom).comp
        (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom =
          (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin (e + 1))).toRingHom :=
      RingHom.ext fun v => hpt v
    have hsys : ((f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom).map
        (LargeCharacteristic.extendVar (σ ⊕ Fin e) k).toRingHom).map α.toRingHom =
          f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin (e + 1))).toRingHom := by
      rw [MonicSystem.map_map, MonicSystem.map_map, hhom]
    refine ⟨by rw [← hsys, hinv₃, hinv₂, hinv], C₃, fun a => ?_, ?_⟩
    · rw [hI₃, hI₂, hI₁, Ideal.map_map, Ideal.map_map, hhom]
    · have hfun : (fun i => α (LargeCharacteristic.extendVar (σ ⊕ Fin e) k
          (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e) (c i)))) =
            fun i => MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin (e + 1)) (c i) :=
        funext fun i => hpt (c i)
      have h₄ := h₃
      rw [hsys, hfun] at h₄
      exact h₄

open Classical in

theorem ClassDD.io_eq_of_fs (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) (g : Gauge N)
    (hg : GoodLarge g) (hdim₁ : ringKrullDim D₁ < N) (hdim₂ : ringKrullDim D₂ < N) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ)) :
    ClassDD.io D₂ g = ClassDD.io D₁ g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a = (ClassDD.dIdeal D₁ g a).map θ) ∧
      ClassDD.pStar D₂ g = (ClassDD.pStar D₁ g).map θ := by
  classical
  have : IsNoetherianRing D₁ := hD₁.isNoetherianRing
  have : IsNoetherianRing D₂ := hD₂.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D₂) D₂ := hD₂.isAdicComplete
  have : IsLocalHom ι₂ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hm₂ : (maximalIdeal O₂).map ι₂ = maximalIdeal D₂ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₂
  have hθm : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.comp_apply]
    exact map_nonunit ι₂ _ (map_nonunit ρ x hx)
  have : IsLocalHom θ := ((local_hom_TFAE θ).out 3 1).mp hθm
  set j : ResidueField D₁ →+* ResidueField D₂ := ResidueField.map θ with hjdef
  obtain ⟨n, φ₁, hφ₁, -⟩ := ClassDD.exists_isReductionProjection hD₁
  have hφ₁loc := hφ₁.isProjection.isLocalHom
  have hcard₁ : Fintype.card (Fin n) ≤ N :=
    (LocalInvariant.card_lt_of_isProjection hD₁ hφ₁.isProjection hdim₁).le
  have hi₁ : ∀ c, residue D₁ (φ₁ (MvPowerSeries.C c)) = c := hφ₁.isProjection.residue_apply_C
  obtain ⟨i₂, hi₂res, hi₂E⟩ :=
    CharZero.exists_coefficientField_of_ringHom (D := D₂) (θ.comp (φ₁.comp MvPowerSeries.C))
  have hi₂j : ∀ c, i₂ (j c) = θ (φ₁ (MvPowerSeries.C c)) := fun c => by
    have h := hi₂E c
    simp only [RingHom.comp_apply] at h
    rw [← ResidueField.map_residue θ, hi₁] at h
    exact h

  set I₀ := (maximalIdeal O₁).map ρ with hI₀
  have := hS
  have hmS₀ : (maximalIdeal O₂).map (Ideal.Quotient.mk I₀) = maximalIdeal (O₂ ⧸ I₀) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨e, he⟩ : ∃ e : ℕ,
      e = Module.finrank (ResidueField (O₂ ⧸ I₀)) (CotangentSpace (O₂ ⧸ I₀)) := ⟨_, rfl⟩
  let bz : Module.Basis (Fin e) (ResidueField (O₂ ⧸ I₀)) (CotangentSpace (O₂ ⧸ I₀)) :=
    Module.finBasisOfFinrankEq _ _ he.symm
  choose w hw using fun i : Fin e =>
    Ideal.toCotangent_surjective (maximalIdeal (O₂ ⧸ I₀)) (bz i)
  have hspan0 : Ideal.span (Set.range fun i => (w i : O₂ ⧸ I₀)) = maximalIdeal (O₂ ⧸ I₀) := by
    have h1 : Submodule.span (ResidueField (O₂ ⧸ I₀))
        ((maximalIdeal (O₂ ⧸ I₀)).toCotangent '' Set.range w) = ⊤ := by
      rw [← Set.range_comp]
      have : (maximalIdeal (O₂ ⧸ I₀)).toCotangent ∘ w = bz := funext hw
      rw [this]
      exact bz.span_eq
    rw [CotangentSpace.span_image_eq_top_iff] at h1
    have h2 := congrArg (Submodule.map (maximalIdeal (O₂ ⧸ I₀)).subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h2
    exact h2
  have hdim0 : ringKrullDim (O₂ ⧸ I₀) = (e : WithBot ℕ∞) := by
    rw [he, ← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      IsRegularLocalRing.spanFinrank_maximalIdeal]

  have hIJ : (maximalIdeal D₁).map θ = I₀.map ι₂ := by
    rw [← hm₁, Ideal.map_map, hθ, ← Ideal.map_map]
  set J := (maximalIdeal D₁).map θ with hJdef
  have hIm : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D₂).ne_top hθm
  have : Nontrivial (D₂ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hIm
  have : IsLocalRing (D₂ ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨e₂, he₂⟩ := classDDBaseChange_exists_equiv hι₂
  obtain ⟨eq, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk I₀)
    Ideal.Quotient.mk_surjective (maximalIdeal O₂) (maximalIdeal (O₂ ⧸ I₀)) hmS₀
  have hker : J = ((RingHom.ker (Ideal.Quotient.mk I₀)).map
      (algebraMap O₂ (AdicCompletion (maximalIdeal O₂) O₂))).map (e₂ : _ →+* D₂) := by
    rw [Ideal.mk_ker, Ideal.map_map, hIJ]
    congr 1
    exact (RingHom.ext he₂).symm
  obtain ⟨E⟩ : Nonempty ((D₂ ⧸ J) ≃+* AdicCompletion (maximalIdeal (O₂ ⧸ I₀)) (O₂ ⧸ I₀)) :=
    ⟨(Ideal.quotientEquiv _ _ e₂ hker).symm.trans eq⟩
  have hdimS : ringKrullDim (D₂ ⧸ J) = (e : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv E, CharZero.completion_ringKrullDim (O₂ ⧸ I₀), hdim0]
  have : IsAdicComplete (maximalIdeal (D₂ ⧸ J)) (D₂ ⧸ J) := by
    have h := (IsAdicComplete.congr_ringEquiv (maximalIdeal _) E.symm).mpr inferInstance
    have hm : Ideal.map E.symm (maximalIdeal _) = maximalIdeal (D₂ ⧸ J) :=
      map_maximalIdeal_of_surjective E.symm.toRingHom E.symm.surjective
    rwa [hm] at h
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : (O₂ ⧸ I₀) →+* D₂ ⧸ J, ∀ x, ψ₀ (Ideal.Quotient.mk I₀ x) =
      Ideal.Quotient.mk J (ι₂ x) :=
    ⟨Ideal.quotientMap _ ι₂ (Ideal.map_le_iff_le_comap.1 hIJ.ge), fun x => Ideal.quotientMap_mk⟩
  have hmaxS : maximalIdeal (D₂ ⧸ J) = (maximalIdeal D₂).map (Ideal.Quotient.mk J) :=
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hψ₀max : (maximalIdeal (O₂ ⧸ I₀)).map ψ₀ = maximalIdeal (D₂ ⧸ J) := by
    have hc : ψ₀.comp (Ideal.Quotient.mk I₀) = (Ideal.Quotient.mk J).comp ι₂ :=
      RingHom.ext hψ₀
    rw [← hmS₀, Ideal.map_map, hc, ← Ideal.map_map, hm₂, hmaxS]
  have hspanS : Ideal.span (Set.range fun x => ψ₀ (w x)) = maximalIdeal (D₂ ⧸ J) := by
    have h := congrArg (Ideal.map ψ₀) hspan0
    rw [Ideal.map_span, hψ₀max, ← Set.range_comp] at h
    exact h

  choose o ho using fun i : Fin e => Ideal.Quotient.mk_surjective (w i : O₂ ⧸ I₀)
  have hφ₁X : ∀ k, φ₁ (MvPowerSeries.X k) ∈ maximalIdeal D₁ := fun k =>
    map_nonunit φ₁ _ (by
      rw [← seriesMaximalIdeal_eq]
      exact X_mem_seriesMaximalIdeal k)
  have hθφ₁X : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ J := fun k =>
    Ideal.mem_map_of_mem θ (hφ₁X k)
  have hom : ∀ i, ι₂ (o i) ∈ maximalIdeal D₂ := by
    intro i
    refine map_nonunit ι₂ _ ?_
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := (w i).2
    rw [mem_maximalIdeal, mem_nonunits_iff, ← ho i] at h1
    exact h1 (hu.map _)
  obtain ⟨y2, hy2⟩ : ∃ y2 : Fin n ⊕ Fin e → D₂,
      y2 = Sum.elim (fun k => θ (φ₁ (MvPowerSeries.X k))) (fun i => ι₂ (o i)) := ⟨_, rfl⟩
  have hy2m : ∀ v, y2 v ∈ maximalIdeal D₂ := by
    rintro (k | i)
    · rw [hy2, Sum.elim_inl]
      exact hθm (hθφ₁X k)
    · rw [hy2, Sum.elim_inr]
      exact hom i
  have hspanY : Ideal.span (Set.range fun x : Fin e => Ideal.Quotient.mk J (y2 (Sum.inr x))) =
      maximalIdeal (D₂ ⧸ J) := by
    have : (fun x : Fin e => Ideal.Quotient.mk J (y2 (Sum.inr x))) = fun x => ψ₀ (w x) :=
      funext fun x => by rw [hy2, Sum.elim_inr, ← ho x, hψ₀]
    rw [this, hspanS]

  obtain ⟨φ₂, ⟨hφ₂C, hφ₂X, hφ₂cont⟩, -⟩ := substitution_existsUnique i₂ (maximalIdeal D₂) y2 hy2m
  have hφ₂C' : ∀ c, φ₂ (MvPowerSeries.C c) = i₂ c := fun c => RingHom.congr_fun hφ₂C c

  have : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hεbij : Function.Bijective (ResidueField.map (Ideal.Quotient.mk J)) := by
    refine ⟨(ResidueField.map _).injective, fun c => ?_⟩
    obtain ⟨x, rfl⟩ := residue_surjective c
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨residue D₂ y, ResidueField.map_residue _ y⟩
  obtain ⟨εe, hεe⟩ : ∃ εe : ResidueField D₂ ≃+* ResidueField (D₂ ⧸ J),
      εe = RingEquiv.ofBijective _ hεbij := ⟨_, rfl⟩
  obtain ⟨cS, hcSdef⟩ : ∃ cS : ResidueField (D₂ ⧸ J) →+* D₂ ⧸ J,
      cS = ((Ideal.Quotient.mk J).comp i₂).comp εe.symm.toRingHom := ⟨_, rfl⟩
  have hcS : ∀ c, residue (D₂ ⧸ J) (cS c) = c := by
    intro c
    rw [hcSdef, RingHom.comp_apply, RingHom.comp_apply, ← ResidueField.map_residue, hi₂res]
    conv_rhs => rw [← εe.apply_symm_apply c]
    rw [hεe]
    rfl
  obtain ⟨t, htdef⟩ : ∃ t : Fin e → D₂ ⧸ J,
      t = fun x => Ideal.Quotient.mk J (y2 (Sum.inr x)) := ⟨_, rfl⟩
  have ht : ∀ i, t i ∈ maximalIdeal (D₂ ⧸ J) := by
    intro i
    rw [htdef, hmaxS]
    exact Ideal.mem_map_of_mem _ (hy2m _)
  have hspanT : Ideal.span (Set.range t) = maximalIdeal (D₂ ⧸ J) := by
    rw [htdef, hspanY]
  obtain ⟨ΦS, ⟨hΦSC, hΦSX, -⟩, hΦSuniq⟩ := substitution_existsUnique cS (maximalIdeal _) t ht
  have hbij := cohen_bijective cS hcS hdimS t hspanT ΦS hΦSC hΦSX

  obtain ⟨lam, ⟨hlamC, hlamX, hlamcont⟩, -⟩ := substitution_existsUnique
    ((MvPowerSeries.C : ResidueField D₂ →+* MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂)).comp
      εe.symm.toRingHom)
    (Ideal.span (Set.range (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂))))
    (fun i => MvPowerSeries.X (Sum.inr i)) (fun i => Ideal.subset_span ⟨_, rfl⟩)
  have hspanmap : (Ideal.span (Set.range
      (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂)))).map
      ((Ideal.Quotient.mk J).comp φ₂) ≤ maximalIdeal (D₂ ⧸ J) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [RingHom.comp_apply, hφ₂X, SetLike.mem_coe, hmaxS]
    exact Ideal.mem_map_of_mem _ (hy2m v)
  have hψlam : ((Ideal.Quotient.mk J).comp φ₂).comp lam = ΦS := by
    refine hΦSuniq _ ⟨?_, fun i => ?_, fun N => ?_⟩
    · refine RingHom.ext fun c => ?_
      rw [hcSdef]
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply lam MvPowerSeries.C, hlamC]
      simp only [RingHom.comp_apply]
      rw [hφ₂C']
    · rw [RingHom.comp_apply, hlamX, RingHom.comp_apply, hφ₂X, htdef]
    · calc (seriesMaximalIdeal _ _ ^ N).map (((Ideal.Quotient.mk J).comp φ₂).comp lam)
          = ((seriesMaximalIdeal _ _ ^ N).map lam).map ((Ideal.Quotient.mk J).comp φ₂) := by
            rw [Ideal.map_map]
        _ ≤ ((Ideal.span (Set.range
              (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂)))) ^ N).map
            ((Ideal.Quotient.mk J).comp φ₂) := Ideal.map_mono (hlamcont N)
        _ = ((Ideal.span (Set.range
              (MvPowerSeries.X : _ → MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂)))).map
            ((Ideal.Quotient.mk J).comp φ₂)) ^ N := Ideal.map_pow _ _ _
        _ ≤ maximalIdeal (D₂ ⧸ J) ^ N := Ideal.pow_right_mono hspanmap N
  have hψsurj : Function.Surjective ((Ideal.Quotient.mk J).comp φ₂) := fun y => by
    obtain ⟨x, hx⟩ := hbij.2 y
    exact ⟨lam x, by rw [← hx, ← hψlam]; rfl⟩
  have honto : ∀ y : D₂, ∃ v, y - φ₂ v ∈ J := fun y => by
    obtain ⟨v, hv⟩ := hψsurj (Ideal.Quotient.mk J y)
    exact ⟨v, Ideal.Quotient.eq.1 hv.symm⟩
  have hmax : maximalIdeal D₂ ≤ J ⊔ Ideal.span (Set.range fun v => φ₂ (MvPowerSeries.X v)) := by
    intro y hy
    have h1 : Ideal.Quotient.mk J y ∈ maximalIdeal (D₂ ⧸ J) := by
      rw [hmaxS]
      exact Ideal.mem_map_of_mem _ hy
    rw [← hspanY] at h1
    have h2 : Ideal.span (Set.range fun x : Fin e => Ideal.Quotient.mk J (y2 (Sum.inr x))) ≤
        (Ideal.span (Set.range fun v => φ₂ (MvPowerSeries.X v))).map (Ideal.Quotient.mk J) := by
      rw [Ideal.span_le]
      rintro _ ⟨x, rfl⟩
      show Ideal.Quotient.mk _ (y2 (Sum.inr x)) ∈ _
      rw [← hφ₂X]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)
    have h3 := h2 h1
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm] at h3
    exact h3

  set θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+* MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂) :=
    (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin e)).toRingHom.comp
      (MvPowerSeries.map j) with hθ₀def
  have hθ₀C : ∀ c, θ₀ (MvPowerSeries.C c) = MvPowerSeries.C (j c) := fun c => by
    simp [hθ₀def]
  have hθ₀X : ∀ k, θ₀ (MvPowerSeries.X k) = MvPowerSeries.X (Sum.inl k) := fun k => by
    simp [hθ₀def]
  have hinjmap : Function.Injective (MvPowerSeries.map (σ := Fin n) j) := by
    intro f g h
    ext μ
    have := congrArg (MvPowerSeries.coeff μ) h
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
    exact j.injective this
  have hθ₀inj : Function.Injective θ₀ :=
    (MvPowerSeries.rename_injective (R := ResidueField D₂)
      (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin e)).comp hinjmap
  have hθ₀m : (seriesMaximalIdeal (Fin n) (ResidueField D₁)).map θ₀ ≤
      seriesMaximalIdeal (Fin n ⊕ Fin e) (ResidueField D₂) := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal, hθ₀def, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.constantCoeff_rename,
      MvPowerSeries.constantCoeff_map, mem_seriesMaximalIdeal.1 hv, map_zero]
  have hφ₁m : (seriesMaximalIdeal (Fin n) (ResidueField D₁)).map φ₁ ≤ maximalIdeal D₁ := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap]
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff, mem_seriesMaximalIdeal.1 hv] at h'
    exact not_isUnit_zero h'
  have hy : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ maximalIdeal D₂ := fun k => hθm (hθφ₁X k)
  have hcomp : φ₂.comp θ₀ = θ.comp φ₁ := by
    obtain ⟨Φ, -, huniq⟩ := substitution_existsUnique (θ.comp (φ₁.comp MvPowerSeries.C))
      (maximalIdeal D₂) (fun k => θ (φ₁ (MvPowerSeries.X k))) hy
    have h1 := huniq (φ₂.comp θ₀) ⟨by
        ext c
        rw [RingHom.comp_apply, RingHom.comp_apply, hθ₀C, hφ₂C', hi₂j,
          RingHom.comp_apply, RingHom.comp_apply],
      fun k => by rw [RingHom.comp_apply, hθ₀X, hφ₂X, hy2, Sum.elim_inl],
      fun N => by
        rw [← Ideal.map_map]
        refine (Ideal.map_mono ?_).trans (hφ₂cont N)
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono hθ₀m N⟩
    have h2 := huniq (θ.comp φ₁) ⟨by rw [RingHom.comp_assoc], fun k => rfl, fun N => by
        rw [← Ideal.map_map]
        calc _ ≤ ((maximalIdeal D₁) ^ N).map θ := Ideal.map_mono (by
              rw [Ideal.map_pow]
              exact Ideal.pow_right_mono hφ₁m N)
          _ ≤ maximalIdeal D₂ ^ N := by
              rw [Ideal.map_pow]
              exact Ideal.pow_right_mono hθm N⟩
    rw [h1, h2]

  have hkerV : ∀ v, φ₂ v ∈ J → v ∈ Ideal.span (Set.range fun k => θ₀ (MvPowerSeries.X k)) := by
    have hK : (Set.range fun k => θ₀ (MvPowerSeries.X k)) = Set.range fun k : Fin n =>
        (MvPowerSeries.X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂)) := by
      simp only [hθ₀X]
    rw [hK]
    have hXm : ∀ k : Fin n, (MvPowerSeries.X (Sum.inl k) :
        MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂)) ∈
          maximalIdeal (MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂)) := fun k =>
      classDDBaseChange_mem_maximalIdeal (MvPowerSeries.constantCoeff_X _)
    have : IsRegularLocalRing (MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂)) :=
      isRegularLocalRing_mvPowerSeries _ _
    obtain ⟨hKreg, hKdim⟩ := regularQuotient_of_independent
      (fun k : Fin n => (MvPowerSeries.X (Sum.inl k) :
        MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂))) hXm
      (fun a ha k => classDDBaseChange_X_independent a ha k)
    set K := Ideal.span (Set.range fun k : Fin n =>
      (MvPowerSeries.X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂))) with hKdef
    have : IsRegularLocalRing (MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂) ⧸ K) := hKreg
    have hKdim' : ringKrullDim (MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂) ⧸ K) =
        (e : WithBot ℕ∞) := by
      rw [ringKrullDim_mvPowerSeries, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        at hKdim
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hKdim ⊢
      have h1 : ((Submodule.spanFinrank
          (maximalIdeal (MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂) ⧸ K))) + n : ℕ) =
            n + e := by
        exact_mod_cast hKdim
      exact_mod_cast (by omega : Submodule.spanFinrank
        (maximalIdeal (MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂) ⧸ K)) = e)
    have : IsDomain (MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂) ⧸ K) :=
      IsRegularLocalRing.isDomain _
    have hKle : ∀ a ∈ K, ((Ideal.Quotient.mk J).comp φ₂) a = 0 := by
      intro a ha
      have h1 : K ≤ RingHom.ker ((Ideal.Quotient.mk J).comp φ₂) := by
        rw [hKdef, Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφ₂X, hy2, Sum.elim_inl,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hθφ₁X k
      exact h1 ha
    obtain ⟨ψbar, hψbar⟩ : ∃ ψbar : MvPowerSeries (Fin n ⊕ Fin e) (ResidueField D₂) ⧸ K →+* D₂ ⧸ J,
        ψbar = Ideal.Quotient.lift K ((Ideal.Quotient.mk J).comp φ₂) hKle := ⟨_, rfl⟩
    have hψbarmk : ∀ v, ψbar (Ideal.Quotient.mk K v) = Ideal.Quotient.mk J (φ₂ v) := by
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
        (by rw [hKdim']; exact WithBot.coe_lt_coe.2 (ENat.natCast_lt_top e))
      rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hψbarsurj), hdimS,
        hKdim'] at hlt
      exact lt_irrefl _ hlt
    intro v hv
    have h1 : ψbar (Ideal.Quotient.mk K v) = ψbar 0 := by
      rw [hψbarmk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hv
    exact Ideal.Quotient.eq_zero_iff_mem.1 (hinj h1)

  have hC : ∀ c, residue D₂ (φ₂ (MvPowerSeries.C c)) = c := fun c => by rw [hφ₂C', hi₂res]
  have hX : ∀ v, φ₂ (MvPowerSeries.X v) ∈ maximalIdeal D₂ := fun v => by rw [hφ₂X]; exact hy2m v
  have hflat' : (θ.comp ι₁).Flat := by rw [hθ]; exact hflat
  have hcore := LocalInvariant.baseChangeCore ι₁ (maximalIdeal O₁) hm₁ θ hflat' hθm hφ₁ φ₂ θ₀
    hθ₀inj hcomp hC hX honto hkerV hmax
  have hcard₂ : Fintype.card (Fin n ⊕ Fin e) + 1 ≤ N :=
    LocalInvariant.card_lt_of_isProjection hD₂ hcore.1.isProjection hdim₂
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard₂
  refine classDDBaseChange_io_eq hD₁ hD₂ g hg hdim₁ hdim₂ θ hφ₁ hcore.1 θ₀ hcomp hcore.2
    fun m f c C hJ => ?_
  obtain ⟨C₁, -, -, hI₁, hJ₁⟩ := CharZero.MonicSystem.IsOptimal.map_of_ringHom f g hg hcard₁ j hJ
  have hinv₁ := CharZero.MonicSystem.inv_map_of_ringHom f g hg hcard₁ j
  obtain ⟨hinv₂, C₂, hI₂, hJ₂⟩ := classDDBaseChange_isOptimal_rename g hg e
    (by rw [Fintype.card_fin]; omega) (f.map (MvPowerSeries.map j)) _ C₁ hJ₁
  rw [MonicSystem.map_map] at hinv₂ hJ₂
  exact ⟨by rw [hinv₂, hinv₁], C₂, fun a => by rw [hI₂, hI₁, Ideal.map_map], hJ₂⟩

theorem ClassDD.io_eq_of_sep (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) (g : Gauge N)
    (hg : GoodLarge g) (hdim₁ : ringKrullDim D₁ < N) (hdim₂ : ringKrullDim D₂ < N) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂) :
    ClassDD.io D₂ g = ClassDD.io D₁ g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a = (ClassDD.dIdeal D₁ g a).map θ) ∧
      ClassDD.pStar D₂ g = (ClassDD.pStar D₁ g).map θ := by
  classical
  have : IsNoetherianRing D₁ := hD₁.isNoetherianRing
  have : IsNoetherianRing D₂ := hD₂.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D₂) D₂ := hD₂.isAdicComplete
  have hm₁ := LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hm₂ := LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₂
  have hθm : (maximalIdeal D₁).map θ = maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, ← Ideal.map_map, hS, hm₂]
  have hθloc : IsLocalHom θ := ⟨fun a ha => by
    by_contra h
    have h' : θ a ∈ maximalIdeal D₂ := hθm ▸ Ideal.mem_map_of_mem θ ((mem_maximalIdeal a).2 h)
    exact (mem_maximalIdeal _).1 h' ha⟩
  set j : ResidueField D₁ →+* ResidueField D₂ := ResidueField.map θ with hjdef
  obtain ⟨n, φ₁, hφ₁, -⟩ := ClassDD.exists_isReductionProjection hD₁
  have hφ₁loc := hφ₁.isProjection.isLocalHom
  have hcard₁ : Fintype.card (Fin n) ≤ N :=
    (LocalInvariant.card_lt_of_isProjection hD₁ hφ₁.isProjection hdim₁).le
  have hi₁ : ∀ c, residue D₁ (φ₁ (MvPowerSeries.C c)) = c := hφ₁.isProjection.residue_apply_C
  obtain ⟨i₂, hi₂, hi₂E⟩ :=
    CharZero.exists_coefficientField_of_ringHom (D := D₂) (θ.comp (φ₁.comp MvPowerSeries.C))
  have hi₂j : ∀ c, i₂ (j c) = θ (φ₁ (MvPowerSeries.C c)) := fun c => by
    have h := hi₂E c
    simp only [RingHom.comp_apply] at h
    rw [← ResidueField.map_residue θ, hi₁] at h
    exact h
  have hy : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ maximalIdeal D₂ := fun k => by
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ (MvPowerSeries.X k)
      (isUnit_of_map_unit θ (φ₁ (MvPowerSeries.X k)) h)
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at h'
    simp at h'
  obtain ⟨φ₂, ⟨hφ₂C, hφ₂X, hφ₂pow⟩, -⟩ := substitution_existsUnique i₂ (maximalIdeal D₂)
    (fun k => θ (φ₁ (MvPowerSeries.X k))) hy
  have hφ₂Cc : ∀ c, φ₂ (MvPowerSeries.C c) = i₂ c := fun c => by rw [← hφ₂C, RingHom.comp_apply]
  have hmapm : (seriesMaximalIdeal (Fin n) (ResidueField D₁)).map (MvPowerSeries.map j) ≤
      seriesMaximalIdeal (Fin n) (ResidueField D₂) := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal, MvPowerSeries.constantCoeff_map,
      mem_seriesMaximalIdeal.1 hv, map_zero]
  have hφ₁m : (seriesMaximalIdeal (Fin n) (ResidueField D₁)).map φ₁ ≤ maximalIdeal D₁ := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap]
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff, mem_seriesMaximalIdeal.1 hv] at h'
    exact not_isUnit_zero h'
  have hcomp : φ₂.comp (MvPowerSeries.map j) = θ.comp φ₁ := by
    obtain ⟨Φ, -, huniq⟩ := substitution_existsUnique (θ.comp (φ₁.comp MvPowerSeries.C))
      (maximalIdeal D₂) (fun k => θ (φ₁ (MvPowerSeries.X k))) hy
    have h1 := huniq (φ₂.comp (MvPowerSeries.map j)) ⟨by
        ext c
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPowerSeries.map_C, hφ₂Cc, hi₂j,
          RingHom.comp_apply, RingHom.comp_apply],
      fun k => by rw [RingHom.comp_apply, MvPowerSeries.map_X, hφ₂X],
      fun N => by
        rw [← Ideal.map_map]
        refine (Ideal.map_mono ?_).trans (hφ₂pow N)
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono hmapm N⟩
    have h2 := huniq (θ.comp φ₁) ⟨by rw [RingHom.comp_assoc], fun k => rfl, fun N => by
        rw [← Ideal.map_map]
        calc _ ≤ ((maximalIdeal D₁) ^ N).map θ := Ideal.map_mono (by
              rw [Ideal.map_pow]
              exact Ideal.pow_right_mono hφ₁m N)
          _ = maximalIdeal D₂ ^ N := by rw [Ideal.map_pow, hθm]⟩
    rw [h1, h2]
  have hinjmap : Function.Injective (MvPowerSeries.map (σ := Fin n) j) := by
    intro f g h
    ext μ
    have := congrArg (MvPowerSeries.coeff μ) h
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
    exact j.injective this
  have hC : ∀ c, residue D₂ (φ₂ (MvPowerSeries.C c)) = c := fun c => by rw [hφ₂Cc, hi₂]
  have hX : ∀ k, φ₂ (MvPowerSeries.X k) ∈ maximalIdeal D₂ := fun k => by rw [hφ₂X]; exact hy k
  have hflat' : (θ.comp ι₁).Flat := by rw [hθ]; exact hflat
  have hcore := LocalInvariant.baseChangeCore ι₁ (maximalIdeal O₁) hm₁ θ hflat' hθm.le hφ₁ φ₂
    (MvPowerSeries.map j) hinjmap hcomp hC hX
    (fun y => ⟨MvPowerSeries.C (residue D₂ y), by
      rw [hθm, ← residue_eq_zero_iff, map_sub, hC, sub_self]⟩)
    (fun v hv => by
      rw [hθm, ← residue_eq_zero_iff, LocalInvariant.baseChangeCore_residue φ₂ hC hX] at hv
      have h1 : v ∈ Ideal.span
          (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) (ResidueField D₂))) :=
        MonicSystem.riTay_seriesMaximalIdeal_le_span (mem_seriesMaximalIdeal.2 hv)
      convert h1 using 3
      funext k
      exact MvPowerSeries.map_X j k)
    (by rw [hθm]; exact le_sup_left)
  refine classDDBaseChange_io_eq hD₁ hD₂ g hg hdim₁ hdim₂ θ hφ₁ hcore.1 (MvPowerSeries.map j)
    hcomp hcore.2 fun m f c C hJ => ?_
  obtain ⟨C', -, -, hI, hJ'⟩ := CharZero.MonicSystem.IsOptimal.map_of_ringHom f g hg hcard₁ j hJ
  exact ⟨CharZero.MonicSystem.inv_map_of_ringHom f g hg hcard₁ j, C', hI, hJ'⟩

end BaseChange

end LargeCharacteristic.CharZero

end
