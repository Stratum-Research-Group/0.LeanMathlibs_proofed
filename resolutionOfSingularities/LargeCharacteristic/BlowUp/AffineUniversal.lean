import LargeCharacteristic.BlowUp.AffineChart
import LargeCharacteristic.BlowUp.Cartier

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic.BlowUp

variable {R : CommRingCat.{u}}

section AffineUniversalHelpers

open Polynomial

section RingLevel

variable {C : Type*} [CommRing C]

theorem affineUniversal_span_eq_span {f a : C} (hf : f ∈ nonZeroDivisors C)
    (h : Ideal.span {a} = Ideal.span {f}) : ∃ u : Cˣ, a = u * f := by
  have ha : a ∈ Ideal.span {f} := h ▸ Ideal.mem_span_singleton_self a
  have hf' : f ∈ Ideal.span {a} := h.symm ▸ Ideal.mem_span_singleton_self f
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hf'
  have hdc : (d * c - 1) * f = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hc, hd, sub_self]
  have h1 : d * c = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hf) _ hdc)
  refine ⟨⟨c, d, ?_, h1⟩, ?_⟩
  · rw [mul_comm]; exact h1
  · exact hc.symm

theorem affineUniversal_unit_mul_mem_nonZeroDivisors {f : C} (hf : f ∈ nonZeroDivisors C)
    (u : Cˣ) : (u : C) * f ∈ nonZeroDivisors C :=
  Submonoid.mul_mem _ (IsUnit.mem_nonZeroDivisors u.isUnit) hf

theorem affineUniversal_mem_nonZeroDivisors_of_span_eq {f a : C} (hf : f ∈ nonZeroDivisors C)
    (h : Ideal.span {a} = Ideal.span {f}) : a ∈ nonZeroDivisors C := by
  obtain ⟨u, rfl⟩ := affineUniversal_span_eq_span hf h
  exact affineUniversal_unit_mul_mem_nonZeroDivisors hf u

theorem affineUniversal_ringHom_ext {P A : Type*} [CommRing P] [CommRing A] (ψ : P →+* A) (g : P)
    (hA : ∀ y : A, ∃ (n : ℕ) (b : P), y * ψ (g ^ n) = ψ b) (α β : A →+* C)
    (h : α.comp ψ = β.comp ψ) (hg : α (ψ g) ∈ nonZeroDivisors C) : α = β := by
  ext y
  obtain ⟨n, b, hb⟩ := hA y
  have e : ∀ r, α (ψ r) = β (ψ r) := fun r => RingHom.congr_fun h r
  have hα : α y * α (ψ g) ^ n = α (ψ b) := by rw [← map_pow, ← map_pow, ← map_mul, hb]
  have hβ : β y * α (ψ g) ^ n = β (ψ b) := by
    rw [e, ← map_pow, ← map_pow, ← map_mul, hb]
  have hn : α (ψ g) ^ n ∈ nonZeroDivisors C := pow_mem hg n
  have : (α y - β y) * α (ψ g) ^ n = 0 := by rw [sub_mul, hα, hβ, e, sub_self]
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hn) _ this)

theorem affineUniversal_map_iso {C' : Type*} [CommRing C'] (e : C ≃+* C') {K : Ideal C} {f : C}
    (hK : K = Ideal.span {f}) (hf : f ∈ nonZeroDivisors C) :
    K.map (e : C →+* C') = Ideal.span {e f} ∧ e f ∈ nonZeroDivisors C' := by
  refine ⟨by rw [hK, Ideal.map_span, Set.image_singleton]; rfl, ?_⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  have h0 : e.symm y * f = 0 := by
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero, hy]
  have := (mem_nonZeroDivisors_iff_right.mp hf) _ h0
  simpa using congrArg e this

end RingLevel

section Rees

variable {C : Type u} [CommRing C]

theorem affineUniversal_exists_reesHom (J : Ideal R) (φ : R →+* C) {f : C}
    (hf : f ∈ nonZeroDivisors C) (hJ : J.map φ = Ideal.span {f}) :
    ∃ ψ : reesAlgebra J →+* C, (∀ r : R, ψ (algebraMap R (reesAlgebra J) r) = φ r) ∧
      ∀ {g : R} (hg : g ∈ J), ψ (reesDegOne J hg) * f = φ g := by
  let ε := algebraMap C (Localization.Away f)
  have hinj : Function.Injective ε :=
    IsLocalization.injective (Localization.Away f) (Submonoid.powers_le.mpr hf)
  let ev : reesAlgebra J →+* Localization.Away f :=
    (Polynomial.eval₂RingHom (ε.comp φ) (IsLocalization.Away.invSelf f)).comp
      (reesAlgebra J).val.toRingHom
  have hev_apply : ∀ s, ev s = Polynomial.eval₂ (ε.comp φ) (IsLocalization.Away.invSelf f)
      (s : R[X]) := fun s => rfl
  have hev : ∀ s, ev s ∈ ε.range := by
    intro s
    have hs := (mem_reesAlgebra_iff J (s : R[X])).mp s.2
    rw [hev_apply, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Subring.sum_mem _ fun n _ => ?_
    have hmem : φ ((s : R[X]).coeff n) ∈ Ideal.span {f ^ n} := by
      rw [← Ideal.span_singleton_pow, ← hJ, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem φ (hs n)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨c, ?_⟩
    rw [RingHom.comp_apply, ← hc, map_mul, map_pow, mul_assoc, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  let ψ₀ := ev.codRestrict ε.range hev
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  let ψ : reesAlgebra J →+* C := e.symm.toRingHom.comp ψ₀
  have hψ : ∀ s, ε (ψ s) = ev s := by
    intro s
    have h1 : e (ψ s) = ψ₀ s := by simp [ψ]
    have h2 := congrArg Subtype.val h1
    rwa [RingEquiv.ofLeftInverse_apply] at h2
  refine ⟨ψ, fun r => hinj ?_, fun {g} hg => hinj ?_⟩
  · rw [hψ, hev_apply]
    simp
  · rw [map_mul, hψ, hev_apply]
    simp only [reesDegOne, Polynomial.eval₂_monomial, RingHom.comp_apply, pow_one]
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf f), IsLocalization.Away.mul_invSelf,
      mul_one]

theorem affineUniversal_irrelevant_map (J : Ideal R) (φ : R →+* C) {f : C}
    (hf : f ∈ nonZeroDivisors C) (hJ : J.map φ = Ideal.span {f}) (ψ : reesAlgebra J →+* C)
    (hψ : ∀ {g : R} (hg : g ∈ J), ψ (reesDegOne J hg) * f = φ g) :
    (HomogeneousIdeal.irrelevant (reesGrading J)).toIdeal.map ψ = ⊤ := by
  set K := (HomogeneousIdeal.irrelevant (reesGrading J)).toIdeal.map ψ
  have hle : J.map φ ≤ K * Ideal.span {f} := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, ← hψ hg]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem ψ
      (HomogeneousIdeal.mem_irrelevant_of_mem (𝒜 := reesGrading J) one_pos (reesDegOne_mem J hg)))
      (Ideal.mem_span_singleton_self f)
  rw [hJ] at hle
  obtain ⟨z, hz, hzf⟩ := Ideal.mem_mul_span_singleton.mp (hle (Ideal.mem_span_singleton_self f))
  have h0 : (z - 1) * f = 0 := by rw [sub_mul, hzf, one_mul, sub_self]
  have hz1 : z = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hf) _ h0)
  exact (Ideal.eq_top_iff_one K).mpr (hz1 ▸ hz)

end Rees

section Chart

noncomputable def affineUniversalChartHom (J : Ideal R) {g : R} (hg : g ∈ J) :
    R →+* HomogeneousLocalization.Away (reesGrading J) (reesDegOne J hg) :=
  (HomogeneousLocalization.fromZeroRingHom (reesGrading J)
    (Submonoid.powers (reesDegOne J hg))).comp (algebraMap R (reesGrading J 0))

theorem affineUniversalChartHom_val (J : Ideal R) {g : R} (hg : g ∈ J) (r : R) :
    (affineUniversalChartHom J hg r).val = Localization.mk (algebraMap R (reesAlgebra J) r) 1 :=
  rfl

theorem affineUniversal_reesDegOne_coe (J : Ideal R) {g : R} (hg : g ∈ J) :
    (reesDegOne J hg : R[X]) = Polynomial.C g * Polynomial.X := by
  rw [Polynomial.C_mul_X_eq_monomial]
  rfl

theorem affineUniversal_reesDegOne_mem (J : Ideal R) {g : R} (hg : g ∈ J) :
    reesDegOne J hg ∈ reesGrading J (1 • 1) := by
  rw [smul_eq_mul, mul_one]
  exact reesDegOne_mem J hg

theorem affineUniversal_chart_map_eq (J : Ideal R) {g : R} (hg : g ∈ J) :
    J.map (affineUniversalChartHom J hg) = Ideal.span {affineUniversalChartHom J hg g} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    refine ⟨HomogeneousLocalization.Away.mk (reesGrading J) (reesDegOne_mem J hg) 1
      (reesDegOne J ha) (affineUniversal_reesDegOne_mem J ha), ?_⟩
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      affineUniversalChartHom_val, affineUniversalChartHom_val, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    apply Subtype.ext
    simp only [OneMemClass.coe_one, one_mul, MulMemClass.coe_mul, pow_one, mul_one, affineUniversal_reesDegOne_coe, Subalgebra.coe_algebraMap,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hg

theorem affineUniversal_chart_mem_nonZeroDivisors (J : Ideal R) {g : R} (hg : g ∈ J) :
    affineUniversalChartHom J hg g ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reesGrading J) (reesDegOne_mem J hg) y
  have h1 := congrArg HomogeneousLocalization.val hy
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
    affineUniversalChartHom_val, Localization.mk_mul, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h1
  obtain ⟨⟨m, k, rfl⟩, hm⟩ := h1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨reesDegOne J hg ^ (k + 1), k + 1, rfl⟩, ?_⟩
  apply Subtype.ext
  have hm' := congrArg (fun s : reesAlgebra J => (s : R[X]) * Polynomial.X) hm
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero, zero_mul,
    Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at hm'
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero,
    affineUniversal_reesDegOne_coe] at hm' ⊢
  rw [← hm']
  ring

theorem affineUniversal_chart_exists_mul_pow (J : Ideal R) {g : R} (hg : g ∈ J)
    (y : HomogeneousLocalization.Away (reesGrading J) (reesDegOne J hg)) :
    ∃ (n : ℕ) (b : R), y * affineUniversalChartHom J hg (g ^ n) =
      affineUniversalChartHom J hg b := by
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reesGrading J) (reesDegOne_mem J hg) y
  obtain ⟨c, hc⟩ := (mem_reesGrading_iff J _ a).mp ha
  refine ⟨n, c, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
    affineUniversalChartHom_val, affineUniversalChartHom_val, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  simp only [OneMemClass.coe_one, one_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    mul_one, ← hc, affineUniversal_reesDegOne_coe, Subalgebra.coe_algebraMap,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← Polynomial.C_pow]
  ring

theorem affineUniversal_chart_isLocalizationElem (J : Ideal R) {g g' : R} (hg : g ∈ J)
    (hg' : g' ∈ J) :
    HomogeneousLocalization.Away.isLocalizationElem (reesDegOne_mem J hg') (reesDegOne_mem J hg) *
      affineUniversalChartHom J hg' g' = affineUniversalChartHom J hg' g := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
    affineUniversalChartHom_val, affineUniversalChartHom_val, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  simp only [OneMemClass.coe_one, one_mul, MulMemClass.coe_mul,
    pow_one, mul_one, affineUniversal_reesDegOne_coe, Subalgebra.coe_algebraMap,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

end Chart

section SchemeLevel

noncomputable def affineUniversalGlobalHom {T : Scheme.{u}} (h : T ⟶ Spec R) : R →+* Γ(T, ⊤) :=
  h.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom

theorem affineUniversalGlobalHom_comp {T T' : Scheme.{u}} (k : T' ⟶ T) (h : T ⟶ Spec R) :
    affineUniversalGlobalHom (k ≫ h) = k.appTop.hom.comp (affineUniversalGlobalHom h) :=
  rfl

theorem affineUniversalGlobalHom_SpecMap {A : CommRingCat.{u}} {T : Scheme.{u}} (k : T ⟶ Spec A)
    (ψ : R ⟶ A) :
    affineUniversalGlobalHom (k ≫ Spec.map ψ) = (affineUniversalGlobalHom k).comp ψ.hom := by
  have e := Scheme.ΓSpecIso_inv_naturality ψ
  ext r
  have e' := congrArg (fun φ : R ⟶ Γ(Spec A, ⊤) => k.appTop (φ r)) e
  simp only [CommRingCat.comp_apply] at e'
  exact e'.symm

theorem affineUniversal_toSpecΓ_globalHom {T : Scheme.{u}} (h : T ⟶ Spec R) :
    T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (affineUniversalGlobalHom h)) = h := by
  have e : CommRingCat.ofHom (affineUniversalGlobalHom h) = (Scheme.ΓSpecIso R).inv ≫ h.appTop :=
    rfl
  rw [e, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  exact Category.comp_id _

theorem affineUniversal_ideal_top (J : Ideal R) {T : Scheme.{u}} [IsAffine T] (h : T ⟶ Spec R) :
    (inverseImageIdeal (specIdealSheaf J) h).ideal ⟨⊤, isAffineOpen_top T⟩ =
      J.map (affineUniversalGlobalHom h) := by
  rw [inverseImageIdeal_ideal (specIdealSheaf J) h ⟨⊤, isAffineOpen_top _⟩
    ⟨⊤, isAffineOpen_top T⟩ (by simp), specIdealSheaf,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  simp [affineUniversalGlobalHom, Scheme.Hom.appLE, Scheme.Hom.appTop]
  rfl

theorem affineUniversal_map_commRingIso {C C' : CommRingCat.{u}} (e : C ≅ C') {K : Ideal C} {f : C}
    (hK : K = Ideal.span {f}) (hf : f ∈ nonZeroDivisors C) :
    K.map e.hom.hom = Ideal.span {e.hom f} ∧ e.hom f ∈ nonZeroDivisors C' :=
  affineUniversal_map_iso e.commRingCatIsoToRingEquiv hK hf

theorem affineUniversal_isEffectiveCartier_spec (J : Ideal R) {A : CommRingCat.{u}} (ψ : R ⟶ A)
    {f : A} (hf : f ∈ nonZeroDivisors A) (hJ : J.map ψ.hom = Ideal.span {f}) :
    IsEffectiveCartier (inverseImageIdeal (specIdealSheaf J) (Spec.map ψ)) := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, (Scheme.ΓSpecIso A).inv f, ?_⟩
  have e := affineUniversalGlobalHom_SpecMap (𝟙 (Spec A)) ψ
  rw [Category.id_comp] at e
  rw [affineUniversal_ideal_top, e, ← Ideal.map_map]
  have := affineUniversal_map_commRingIso (Scheme.ΓSpecIso A).symm hJ hf
  exact ⟨this.1, this.2⟩

theorem affineUniversal_ideal_top_affineOpen (J : Ideal R) {T : Scheme.{u}} (h : T ⟶ Spec R)
    (V : T.affineOpens) :
    have : IsAffine V.1.toScheme := V.2
    (inverseImageIdeal (specIdealSheaf J) h).ideal
      ⟨V.1.ι ''ᵁ ⊤, V.1.ι_image_top.symm ▸ V.2⟩ =
      J.map (affineUniversalGlobalHom (V.1.ι ≫ h)) := by
  have : IsAffine V.1.toScheme := V.2
  rw [← affineUniversal_ideal_top, inverseImageIdeal, inverseImageIdeal,
    Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion _ V.1.ι]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  exact (Ideal.comap_id _).symm

theorem affineUniversal_principal_affineOpen (J : Ideal R) {T : Scheme.{u}} (h : T ⟶ Spec R)
    (V : T.affineOpens) (f : Γ(T, V))
    (hV : (inverseImageIdeal (specIdealSheaf J) h).ideal V = Ideal.span {f})
    (hf : f ∈ nonZeroDivisors Γ(T, V)) :
    ∃ f' : Γ(V.1.toScheme, ⊤), J.map (affineUniversalGlobalHom (V.1.ι ≫ h)) = Ideal.span {f'} ∧
      f' ∈ nonZeroDivisors Γ(V.1.toScheme, ⊤) := by
  have key : ∀ W : T.affineOpens, W = V → ∃ f : Γ(T, W),
      (inverseImageIdeal (specIdealSheaf J) h).ideal W = Ideal.span {f} ∧
        f ∈ nonZeroDivisors Γ(T, W) := by
    rintro W rfl
    exact ⟨f, hV, hf⟩
  obtain ⟨f', h1, h2⟩ := key ⟨V.1.ι ''ᵁ ⊤, V.1.ι_image_top.symm ▸ V.2⟩
    (Subtype.ext V.1.ι_image_top)
  refine ⟨f', ?_, h2⟩
  rw [← affineUniversal_ideal_top_affineOpen J h V]
  exact h1

variable (J : Ideal R)

theorem affineUniversal_awayι_comp {g : R} (hg : g ∈ J) :
    Proj.awayι (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg) one_pos ≫
      affineBlowUpMap J = Spec.map (CommRingCat.ofHom (affineUniversalChartHom J hg)) := by
  have e := Proj.awayι_toSpecZero (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg) one_pos
  calc _ = (Proj.awayι (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg) one_pos ≫
        Proj.toSpecZero (reesGrading J)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (reesGrading J 0))) := rfl
    _ = _ := by rw [e, ← Spec.map_comp]; rfl

noncomputable def affineUniversalBasicOpen {g : R} (hg : g ∈ J) : (affineBlowUp J).Opens :=
  Proj.basicOpen (reesGrading J) (reesDegOne J hg)

noncomputable def affineUniversalChart {g : R} (hg : g ∈ J) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (reesGrading J) (reesDegOne J hg))) ⟶
      affineBlowUp J :=
  Proj.awayι (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg) one_pos

instance affineUniversalChart_isOpenImmersion {g : R} (hg : g ∈ J) :
    IsOpenImmersion (affineUniversalChart J hg) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ _ _))

theorem affineUniversalChart_opensRange {g : R} (hg : g ∈ J) :
    (affineUniversalChart J hg).opensRange = affineUniversalBasicOpen J hg :=
  Proj.opensRange_awayι _ _ _ _

theorem affineUniversalChart_comp {g : R} (hg : g ∈ J) :
    affineUniversalChart J hg ≫ affineBlowUpMap J =
      Spec.map (CommRingCat.ofHom (affineUniversalChartHom J hg)) :=
  affineUniversal_awayι_comp J hg

theorem affineUniversalChart_preimage {g g' : R} (hg : g ∈ J) (hg' : g' ∈ J) :
    affineUniversalChart J hg' ⁻¹ᵁ affineUniversalBasicOpen J hg =
      (Spec _).basicOpen ((Scheme.ΓSpecIso _).inv (HomogeneousLocalization.Away.isLocalizationElem
        (reesDegOne_mem J hg') (reesDegOne_mem J hg))) :=
  (Proj.awayι_preimage_basicOpen (reesGrading J) (reesDegOne_mem J hg') one_pos
    (reesDegOne_mem J hg) one_pos).trans (basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (reesGrading J) (reesDegOne J hg')))
      (HomogeneousLocalization.Away.isLocalizationElem (reesDegOne_mem J hg')
        (reesDegOne_mem J hg))).symm

theorem affineUniversalBasicOpen_ι {g : R} (hg : g ∈ J) :
    (affineUniversalBasicOpen J hg).ι =
      (Proj.basicOpenIsoSpec (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg)
        one_pos).hom ≫ affineUniversalChart J hg := by
  show (Proj.basicOpen (reesGrading J) (reesDegOne J hg)).ι = _ ≫ Proj.awayι _ _ _ _
  rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]

theorem affineUniversalBasicOpen_iSup :
    ⨆ g : (J : Set R), affineUniversalBasicOpen J g.2 = ⊤ :=
  affineBlowUp_iSup_basicOpen J J (fun _ h => h) (Ideal.span_eq J)

theorem affineUniversalBasicOpen_exists_mem (w : affineBlowUp J) :
    ∃ g : R, ∃ hg : g ∈ J, w ∈ affineUniversalBasicOpen J hg := by
  have : w ∈ (⊤ : (affineBlowUp J).Opens) := trivial
  rw [← affineUniversalBasicOpen_iSup, TopologicalSpace.Opens.mem_iSup] at this
  obtain ⟨⟨g, hg⟩, hw⟩ := this
  exact ⟨g, hg, hw⟩

end SchemeLevel

section Local

theorem affineUniversal_exists_lift_top (J : Ideal R) {Y : Scheme.{u}} (h : Y ⟶ Spec R)
    {f : Γ(Y, ⊤)} (hf : f ∈ nonZeroDivisors Γ(Y, ⊤))
    (hJ : J.map (affineUniversalGlobalHom h) = Ideal.span {f}) :
    ∃ l : Y ⟶ affineBlowUp J, l ≫ affineBlowUpMap J = h := by
  obtain ⟨ψ, hψR, hψg⟩ := affineUniversal_exists_reesHom J (affineUniversalGlobalHom h) hf hJ
  have hirr := affineUniversal_irrelevant_map J _ hf hJ ψ hψg
  refine ⟨Proj.fromOfGlobalSections (reesGrading J) ψ hirr, ?_⟩
  have e := Proj.fromOfGlobalSections_toSpecZero (reesGrading J) ψ hirr
  calc _ = (Proj.fromOfGlobalSections (reesGrading J) ψ hirr ≫ Proj.toSpecZero (reesGrading J)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (reesGrading J 0))) := rfl
    _ = Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (affineUniversalGlobalHom h)) := by
        rw [e, Category.assoc, ← Spec.map_comp]
        congr 2
        ext r
        simp [hψR]
    _ = h := affineUniversal_toSpecΓ_globalHom h

theorem affineUniversal_chart_factor (J : Ideal R) {Y : Scheme.{u}} (h : Y ⟶ Spec R) {g : R}
    (hg : g ∈ J) (m : Y ⟶ affineBlowUp J) (hm : m ≫ affineBlowUpMap J = h)
    (hmg : ∀ y, m y ∈ affineUniversalBasicOpen J hg) :
    ∃ k : Y ⟶ Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesGrading J) (reesDegOne J hg))),
      k ≫ affineUniversalChart J hg = m ∧
      (affineUniversalGlobalHom k).comp (affineUniversalChartHom J hg) =
        affineUniversalGlobalHom h ∧
      J.map (affineUniversalGlobalHom h) = Ideal.span {affineUniversalGlobalHom h g} := by
  have H : Set.range m ⊆ Set.range (affineUniversalChart J hg) := by
    rintro _ ⟨y, rfl⟩
    have := hmg y
    rw [← affineUniversalChart_opensRange] at this
    exact this
  set k := IsOpenImmersion.lift (affineUniversalChart J hg) m H
  have hk : k ≫ affineUniversalChart J hg = m := IsOpenImmersion.lift_fac _ _ _
  have h1 : (affineUniversalGlobalHom k).comp (affineUniversalChartHom J hg) =
      affineUniversalGlobalHom h := by
    rw [← hm, ← hk, Category.assoc, affineUniversalChart_comp, affineUniversalGlobalHom_SpecMap]
    rfl
  refine ⟨k, hk, h1, ?_⟩
  rw [← h1, ← Ideal.map_map, affineUniversal_chart_map_eq, Ideal.map_span, Set.image_singleton]
  rfl

theorem affineUniversal_lift_unique_top (J : Ideal R) {Y : Scheme.{u}} [IsAffine Y]
    (h : Y ⟶ Spec R) {f : Γ(Y, ⊤)} (hf : f ∈ nonZeroDivisors Γ(Y, ⊤))
    (hJ : J.map (affineUniversalGlobalHom h) = Ideal.span {f})
    {g g' : R} (hg : g ∈ J) (hg' : g' ∈ J) (l l' : Y ⟶ affineBlowUp J)
    (hl : l ≫ affineBlowUpMap J = h) (hl' : l' ≫ affineBlowUpMap J = h)
    (hlg : ∀ y, l y ∈ affineUniversalBasicOpen J hg)
    (hlg' : ∀ y, l' y ∈ affineUniversalBasicOpen J hg') : l = l' := by
  obtain ⟨k, hk, hk1, hk2⟩ := affineUniversal_chart_factor J h hg l hl hlg
  obtain ⟨k', hk', hk1', hk2'⟩ := affineUniversal_chart_factor J h hg' l' hl' hlg'
  have hgf : Ideal.span {affineUniversalGlobalHom h g} = Ideal.span {f} := hk2.symm.trans hJ
  have hg'f : Ideal.span {affineUniversalGlobalHom h g'} = Ideal.span {f} := hk2'.symm.trans hJ
  have hgnzd := affineUniversal_mem_nonZeroDivisors_of_span_eq hf hgf
  have hg'nzd := affineUniversal_mem_nonZeroDivisors_of_span_eq hf hg'f
  obtain ⟨u, hu⟩ := affineUniversal_span_eq_span hg'nzd (hgf.trans hg'f.symm)
  have he : affineUniversalGlobalHom k' (HomogeneousLocalization.Away.isLocalizationElem
      (reesDegOne_mem J hg') (reesDegOne_mem J hg)) = u := by
    have h1 := congrArg (affineUniversalGlobalHom k')
      (affineUniversal_chart_isLocalizationElem J hg hg')
    have h2 : ∀ r, affineUniversalGlobalHom k' (affineUniversalChartHom J hg' r) =
        affineUniversalGlobalHom h r := fun r => RingHom.congr_fun hk1' r
    rw [map_mul, h2, h2, hu] at h1
    refine sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hg'nzd) _ ?_)
    rw [sub_mul, h1, sub_self]
  have hl'g : ∀ y, l' y ∈ affineUniversalBasicOpen J hg := by
    have hpre : k' ⁻¹ᵁ (affineUniversalChart J hg' ⁻¹ᵁ affineUniversalBasicOpen J hg) = ⊤ := by
      rw [affineUniversalChart_preimage, Scheme.preimage_basicOpen_top]
      have hu' : k'.appTop ((Scheme.ΓSpecIso _).inv (HomogeneousLocalization.Away.isLocalizationElem
          (reesDegOne_mem J hg') (reesDegOne_mem J hg))) = (u : Γ(Y, ⊤)) := he
      rw [hu', Scheme.basicOpen_of_isUnit _ u.isUnit]
    intro y
    have hy : y ∈ k' ⁻¹ᵁ (affineUniversalChart J hg' ⁻¹ᵁ affineUniversalBasicOpen J hg) := by
      rw [hpre]; trivial
    rw [← hk']
    exact hy
  obtain ⟨k'', hk'', hk1'', -⟩ := affineUniversal_chart_factor J h hg l' hl' hl'g
  have hkk : k = k'' := by
    have hα := affineUniversal_ringHom_ext (affineUniversalChartHom J hg) g
      (affineUniversal_chart_exists_mul_pow J hg) _ _ (hk1.trans hk1''.symm) (by
        have := RingHom.congr_fun hk1 g
        rw [RingHom.comp_apply] at this
        rw [this]
        exact hgnzd)
    apply ext_of_isAffine
    ext x
    have := RingHom.congr_fun hα ((Scheme.ΓSpecIso _).hom x)
    simpa [affineUniversalGlobalHom] using this
  rw [← hk, ← hk'', hkk]

theorem affineUniversal_lift_unique (J : Ideal R) {T : Scheme.{u}} (h : T ⟶ Spec R)
    (hT : IsEffectiveCartier (inverseImageIdeal (specIdealSheaf J) h))
    (l l' : T ⟶ affineBlowUp J) (hl : l ≫ affineBlowUpMap J = h)
    (hl' : l' ≫ affineBlowUpMap J = h) : l = l' := by
  refine Scheme.hom_ext_of_forall l l' fun x => ?_
  obtain ⟨g, hg, hgx⟩ := affineUniversalBasicOpen_exists_mem J (l x)
  obtain ⟨g', hg', hg'x⟩ := affineUniversalBasicOpen_exists_mem J (l' x)
  let O := l ⁻¹ᵁ affineUniversalBasicOpen J hg ⊓ l' ⁻¹ᵁ affineUniversalBasicOpen J hg'
  have hxO : x ∈ O := ⟨hgx, hg'x⟩
  obtain ⟨W, hW, hxW, hWO⟩ := exists_isAffineOpen_mem_and_subset hxO
  obtain ⟨s, hxs, f, hIf, hf⟩ :=
    LargeCharacteristic.BlowUp.IsEffectiveCartier.exists_basicOpen hT ⟨W, hW⟩ x hxW
  have hVO : ∀ y ∈ (T.affineBasicOpen s : T.Opens), y ∈ O := fun y hy =>
    hWO (T.basicOpen_le s hy)
  obtain ⟨f', hJ', hf'⟩ := affineUniversal_principal_affineOpen J h _ f hIf hf
  have : IsAffine (T.affineBasicOpen s : T.Opens).toScheme := (T.affineBasicOpen s).2
  refine ⟨(T.affineBasicOpen s : T.Opens), hxs, ?_⟩
  refine affineUniversal_lift_unique_top J _ hf' hJ' hg hg' _ _
    (by rw [Category.assoc, hl]) (by rw [Category.assoc, hl']) (fun y => ?_) (fun y => ?_)
  · exact (hVO y.1 y.2).1
  · exact (hVO y.1 y.2).2

end Local

end AffineUniversalHelpers

theorem affineBlowUp_isEffectiveCartier (J : Ideal R) :
    IsEffectiveCartier (inverseImageIdeal (specIdealSheaf J) (affineBlowUpMap J)) := by
  refine isEffectiveCartier_of_iSup_eq_top _ (fun g : (J : Set R) => affineUniversalBasicOpen J g.2)
    (affineUniversalBasicOpen_iSup J) fun g => ?_
  have e : (inverseImageIdeal (specIdealSheaf J) (affineBlowUpMap J)).comap
      (affineUniversalChart J g.2) =
      inverseImageIdeal (specIdealSheaf J) (affineUniversalChart J g.2 ≫ affineBlowUpMap J) :=
    (Scheme.IdealSheafData.comap_comp (specIdealSheaf J) _ (affineBlowUpMap J)).symm
  have hc : IsEffectiveCartier ((inverseImageIdeal (specIdealSheaf J) (affineBlowUpMap J)).comap
      (affineUniversalChart J g.2)) := by
    rw [e, affineUniversalChart_comp]
    exact affineUniversal_isEffectiveCartier_spec J _
      (affineUniversal_chart_mem_nonZeroDivisors J g.2) (affineUniversal_chart_map_eq J g.2)
  have := isEffectiveCartier_comap_of_isOpenImmersion hc
    (Proj.basicOpenIsoSpec (reesGrading J) (reesDegOne J g.2) (reesDegOne_mem J g.2) one_pos).hom
  rw [← Scheme.IdealSheafData.comap_comp, ← affineUniversalBasicOpen_ι] at this
  exact this

theorem affineBlowUp_exists_lift (J : Ideal R) {T : Scheme.{u}} (h : T ⟶ Spec R)
    (hT : IsEffectiveCartier (inverseImageIdeal (specIdealSheaf J) h)) :
    ∃ l : T ⟶ affineBlowUp J, l ≫ affineBlowUpMap J = h := by
  have hT2 := hT
  unfold IsEffectiveCartier at hT2
  choose V hxV f hIf hf using hT2
  have hloc : ∀ x, ∃ lx : (V x).1.toScheme ⟶ affineBlowUp J,
      lx ≫ affineBlowUpMap J = (V x).1.ι ≫ h := by
    intro x
    obtain ⟨f', hJ', hf'⟩ := affineUniversal_principal_affineOpen J h (V x) (f x) (hIf x) (hf x)
    exact affineUniversal_exists_lift_top J _ hf' hJ'
  choose lx hlx using hloc
  have hcov : TopologicalSpace.IsOpenCover (fun x => (V x).1) :=
    TopologicalSpace.IsOpenCover.mk
      (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩)
  let 𝒰 := T.openCoverOfIsOpenCover (fun x => (V x).1) hcov
  have hcompat : ∀ x y : T, Limits.pullback.fst (V x).1.ι (V y).1.ι ≫ lx x =
      Limits.pullback.snd (V x).1.ι (V y).1.ι ≫ lx y := by
    intro x y
    have hP : IsEffectiveCartier (inverseImageIdeal (specIdealSheaf J)
        ((Limits.pullback.fst (V x).1.ι (V y).1.ι ≫ (V x).1.ι) ≫ h)) := by
      have e : inverseImageIdeal (specIdealSheaf J)
          ((Limits.pullback.fst (V x).1.ι (V y).1.ι ≫ (V x).1.ι) ≫ h) =
          (inverseImageIdeal (specIdealSheaf J) h).comap
            (Limits.pullback.fst (V x).1.ι (V y).1.ι ≫ (V x).1.ι) :=
        Scheme.IdealSheafData.comap_comp _ _ _
      rw [e]
      exact isEffectiveCartier_comap_of_isOpenImmersion hT _
    refine affineUniversal_lift_unique J _ hP _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hlx]
    · rw [Category.assoc, hlx, ← Category.assoc]
      congr 1
      exact Limits.pullback.condition.symm
  refine ⟨𝒰.glueMorphisms lx hcompat, ?_⟩
  refine 𝒰.hom_ext _ _ fun x => ?_
  have e := Scheme.Cover.ι_glueMorphisms 𝒰 lx hcompat x
  rw [← Category.assoc, e]
  exact hlx x

theorem affineBlowUp_lift_unique (J : Ideal R) {T : Scheme.{u}} (h : T ⟶ Spec R)
    (hT : IsEffectiveCartier (inverseImageIdeal (specIdealSheaf J) h))
    (l l' : T ⟶ affineBlowUp J) (hl : l ≫ affineBlowUpMap J = h)
    (hl' : l' ≫ affineBlowUpMap J = h) : l = l' := by
  exact affineUniversal_lift_unique J h hT l l' hl hl'

theorem affineBlowUp_isBlowUp (J : Ideal R) :
    IsBlowUp (specIdealSheaf J) (affineBlowUpMap J) := by
  refine ⟨affineBlowUp_isEffectiveCartier J, fun T h hT => ?_⟩
  obtain ⟨l, hl⟩ := affineBlowUp_exists_lift J h hT
  exact ⟨l, hl, fun l' hl' => affineBlowUp_lift_unique J h hT l' l hl' hl⟩

end LargeCharacteristic.BlowUp
