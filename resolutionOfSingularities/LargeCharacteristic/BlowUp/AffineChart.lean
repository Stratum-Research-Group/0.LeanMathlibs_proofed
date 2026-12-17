import LargeCharacteristic.BlowUp.Rees

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace LargeCharacteristic.BlowUp

section ChartAlgebra

open HomogeneousLocalization

variable {R : Type u} [CommRing R]

private def chartEval (J : Ideal R) (g : R) : reesAlgebra J →+* Localization.Away g :=
  (Polynomial.eval₂RingHom (algebraMap R (Localization.Away g))
    (IsLocalization.mk' (Localization.Away g) (1 : R)
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g))).comp
    (reesAlgebra J).val.toRingHom

private theorem chartEval_monomial (J : Ideal R) (g : R) (n : ℕ) (a : R)
    (h : Polynomial.monomial n a ∈ reesAlgebra J) :
    chartEval J g ⟨Polynomial.monomial n a, h⟩ =
      IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) := by
  simp only [chartEval, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Subalgebra.coe_val, Polynomial.eval₂_monomial]
  have h1 : IsLocalization.mk' (Localization.Away g) (1 : R)
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g) * algebraMap R _ g = 1 := by
    exact (IsLocalization.mk'_spec (Localization.Away g) (1 : R)
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)).trans (map_one _)
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  change _ * _ * algebraMap R _ (g ^ n) = _
  rw [mul_assoc, map_pow, ← mul_pow, h1, one_pow, mul_one]

private theorem chartEval_degOne (J : Ideal R) {g : R} (hg : g ∈ J) :
    chartEval J g (reesDegOne J hg) = 1 := by
  have := chartEval_monomial J g 1 g (reesDegOne J hg).2
  simp only [pow_one] at this
  rw [show reesDegOne J hg = ⟨Polynomial.monomial 1 g, (reesDegOne J hg).2⟩ from rfl, this]
  exact IsLocalization.mk'_self _ _

private theorem chartEval_isUnit (J : Ideal R) {g : R} (hg : g ∈ J)
    (y : Submonoid.powers (reesDegOne J hg)) : IsUnit (chartEval J g y) := by
  obtain ⟨n, hn⟩ := y.2
  rw [← hn, map_pow, chartEval_degOne J hg, one_pow]
  exact isUnit_one

private def chartHom (J : Ideal R) {g : R} (hg : g ∈ J) :
    Away (reesGrading J) (reesDegOne J hg) →+* Localization.Away g :=
  (IsLocalization.lift (M := Submonoid.powers (reesDegOne J hg))
    (S := Localization.Away (reesDegOne J hg)) (chartEval_isUnit J hg)).comp
    (algebraMap (Away (reesGrading J) (reesDegOne J hg)) (Localization.Away (reesDegOne J hg)))

private theorem chartHom_mk (J : Ideal R) {g : R} (hg : g ∈ J) (n : ℕ) (x : reesAlgebra J)
    (hx : x ∈ reesGrading J (n • 1)) :
    chartHom J hg (Away.mk (reesGrading J) (reesDegOne_mem J hg) n x hx) = chartEval J g x := by
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change _ = chartEval J g (reesDegOne J hg ^ n) * _
  rw [map_pow, chartEval_degOne J hg, one_pow, one_mul]

private theorem chartHom_mem (J : Ideal R) {g : R} (hg : g ∈ J)
    (z : Away (reesGrading J) (reesDegOne J hg)) : chartHom J hg z ∈ blowUpChart J g := by
  obtain ⟨n, ⟨p, hp⟩, hx, rfl⟩ := Away.mk_surjective (reesGrading J) (reesDegOne_mem J hg) z
  rw [chartHom_mk]
  obtain ⟨a, ha⟩ := (mem_reesGrading_iff J _ _).mp hx
  change _ = p at ha
  subst ha
  rw [chartEval_monomial]
  exact (mem_blowUpChart_iff J hg _).mpr ⟨n • 1, a, reesAlgebra.monomial_mem.mp hp, rfl⟩

private theorem chartHom_surj (J : Ideal R) {g : R} (hg : g ∈ J) (y : Localization.Away g)
    (hy : y ∈ blowUpChart J g) : ∃ z, chartHom J hg z = y := by
  obtain ⟨n, a, ha, rfl⟩ := (mem_blowUpChart_iff J hg y).mp hy
  have hmem : Polynomial.monomial n a ∈ reesAlgebra J := reesAlgebra.monomial_mem.mpr ha
  have hdeg : (⟨_, hmem⟩ : reesAlgebra J) ∈ reesGrading J (n • 1) :=
    (mem_reesGrading_iff J _ _).mpr ⟨a, by rw [smul_eq_mul, mul_one]⟩
  refine ⟨Away.mk (reesGrading J) (reesDegOne_mem J hg) n _ hdeg, ?_⟩
  rw [chartHom_mk, chartEval_monomial]

private theorem chartHom_injective (J : Ideal R) {g : R} (hg : g ∈ J) :
    Function.Injective (chartHom J hg) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, ⟨p, hp⟩, hx, rfl⟩ := Away.mk_surjective (reesGrading J) (reesDegOne_mem J hg) z
  obtain ⟨a, ha⟩ := (mem_reesGrading_iff J _ _).mp hx
  change _ = p at ha
  subst ha
  rw [chartHom_mk, chartEval_monomial, IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hz
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨reesDegOne J hg ^ k, k, rfl⟩, ?_⟩
  apply Subtype.ext
  change (reesDegOne J hg : Polynomial R) ^ k * Polynomial.monomial (n • 1) a = 0
  change Polynomial.monomial 1 g ^ k * Polynomial.monomial (n • 1) a = 0
  rw [Polynomial.monomial_pow, Polynomial.monomial_mul_monomial]
  change g ^ k * a = 0 at hk
  rw [hk, Polynomial.monomial_zero_right]

private def chartEquiv (J : Ideal R) {g : R} (hg : g ∈ J) :
    Away (reesGrading J) (reesDegOne J hg) ≃+* blowUpChart J g :=
  RingEquiv.ofBijective ((chartHom J hg).codRestrict (blowUpChart J g) (chartHom_mem J hg))
    ⟨fun _ _ h => chartHom_injective J hg (congrArg Subtype.val h),
     fun y => by
      obtain ⟨z, hz⟩ := chartHom_surj J hg y.1 y.2
      exact ⟨z, Subtype.ext hz⟩⟩

private theorem chartEquiv_algebraMap (J : Ideal R) {g : R} (hg : g ∈ J) (r : R) :
    chartEquiv J hg (fromZeroRingHom (reesGrading J) _ (algebraMap R (reesGrading J 0) r)) =
      algebraMap R (blowUpChart J g) r := by
  apply Subtype.ext
  change chartHom J hg _ = algebraMap R (Localization.Away g) r
  have hv : ∀ y : reesGrading J 0,
      (fromZeroRingHom (reesGrading J) (Submonoid.powers (reesDegOne J hg)) y).val =
      algebraMap (reesAlgebra J) (Localization.Away (reesDegOne J hg)) (y : reesAlgebra J) := by
    intro y
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  rw [hv, IsLocalization.lift_eq]
  simp [chartEval]

end ChartAlgebra

section Cover

variable {R : Type u} [CommRing R]

private theorem chart_monomial_mem_span (J : Ideal R) (G : Set R) (hG : G ⊆ J)
    (hspan : Ideal.span G = J) (k : ℕ) (a : R) (ha : a ∈ J ^ (k + 1)) :
    (⟨Polynomial.monomial (k + 1) a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra J) ∈
      Ideal.span (Set.range fun g : G => reesDegOne J (hG g.2)) := by
  set S := Ideal.span (Set.range fun g : G => reesDegOne J (hG g.2))
  let T : Submodule R R := Submodule.comap (Polynomial.monomial (k + 1))
    (Submodule.map (reesAlgebra J).val.toLinearMap (S.restrictScalars R))
  suffices h : J ^ (k + 1) ≤ T by
    obtain ⟨y, hy, hya⟩ := h ha
    have : y = ⟨_, reesAlgebra.monomial_mem.mpr ha⟩ := Subtype.ext hya
    rw [← this]
    exact hy
  rw [pow_succ, Submodule.mul_le]
  intro b hb c hc
  have key : ∀ c ∈ G, b * c ∈ T := by
    intro c hcG
    have hbm : Polynomial.monomial k b ∈ reesAlgebra J := reesAlgebra.monomial_mem.mpr hb
    refine ⟨⟨_, hbm⟩ * reesDegOne J (hG hcG), ?_, ?_⟩
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨c, hcG⟩, rfl⟩)
    · change Polynomial.monomial k b * Polynomial.monomial 1 c = Polynomial.monomial (k + 1) (b * c)
      rw [Polynomial.monomial_mul_monomial]
  have hle : Submodule.span R G ≤ T.comap (LinearMap.mulLeft R b) :=
    Submodule.span_le.mpr fun c hcG => key c hcG
  rw [← hspan] at hc
  exact hle hc

end Cover

variable {R : CommRingCat.{u}}

def affineBlowUp (J : Ideal R) : Scheme.{u} :=
  Proj (reesGrading J)

def affineBlowUpMap (J : Ideal R) : affineBlowUp J ⟶ Spec R :=
  Proj.toSpecZero (reesGrading J) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (reesGrading J 0)))

theorem affineBlowUp_chart (J : Ideal R) {g : R} (hg : g ∈ J) :
    ∃ ι : Spec (CommRingCat.of (blowUpChart J g)) ⟶ affineBlowUp J,
      ∃ _ : IsOpenImmersion ι,
      ι.opensRange = Proj.basicOpen (reesGrading J) (reesDegOne J hg) ∧
      ι ≫ affineBlowUpMap J = Spec.map (CommRingCat.ofHom (algebraMap R (blowUpChart J g))) := by
  let e := (chartEquiv J hg).toCommRingCatIso
  let ι₀ : Spec (CommRingCat.of (HomogeneousLocalization.Away (reesGrading J) (reesDegOne J hg))) ⟶
      affineBlowUp J :=
    Proj.awayι (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg) one_pos
  have hι₀ : IsOpenImmersion ι₀ :=
    inferInstanceAs
      (IsOpenImmersion (Proj.awayι (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg) one_pos))
  have hr : ι₀.opensRange = Proj.basicOpen (reesGrading J) (reesDegOne J hg) :=
    Proj.opensRange_awayι (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg) one_pos
  have hc : ι₀ ≫ affineBlowUpMap J =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (reesGrading J) _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (reesGrading J 0))) := by
    show Proj.awayι (reesGrading J) (reesDegOne J hg) (reesDegOne_mem J hg) one_pos ≫
      Proj.toSpecZero (reesGrading J) ≫ Spec.map _ = _
    rw [Proj.awayι_toSpecZero_assoc]
  have : IsIso (Spec.map e.hom) := inferInstance
  refine ⟨Spec.map e.hom ≫ ι₀, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.opensRange_comp_of_isIso, hr]
  · rw [Category.assoc, hc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact congrArg Subtype.val (chartEquiv_algebraMap J hg r)

theorem affineBlowUp_iSup_basicOpen (J : Ideal R) (G : Set R) (hG : G ⊆ J)
    (hspan : Ideal.span G = J) :
    ⨆ g : G, Proj.basicOpen (reesGrading J) (reesDegOne J (hG g.2)) = ⊤ := by
  classical
  apply Proj.iSup_basicOpen_eq_top
  intro x hx
  have hx0 := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hx
  rw [← DirectSum.sum_support_decompose (reesGrading J) x]
  refine Ideal.sum_mem _ fun i _ => ?_
  rcases i with _ | k
  · have : (DirectSum.decompose (reesGrading J) x 0 : reesAlgebra J) = 0 := by
      rw [← GradedRing.proj_apply]
      exact hx0
    rw [this]
    exact zero_mem _
  · obtain ⟨a, ha⟩ := (mem_reesGrading_iff J _ _).mp
      (DirectSum.decompose (reesGrading J) x (k + 1)).2
    have hmem : Polynomial.monomial (k + 1) a ∈ reesAlgebra J := by
      rw [ha]
      exact Subtype.prop _
    have : (DirectSum.decompose (reesGrading J) x (k + 1) : reesAlgebra J) = ⟨_, hmem⟩ :=
      Subtype.ext ha.symm
    rw [this]
    exact chart_monomial_mem_span J G hG hspan k a (reesAlgebra.monomial_mem.mp hmem)

theorem isProper_affineBlowUpMap (J : Ideal R) (hJ : J.FG) : IsProper (affineBlowUpMap J) := by
  have := reesGrading_finiteType J hJ
  have : IsIso (CommRingCat.ofHom (algebraMap R (reesGrading J 0))) :=
    (RingEquiv.ofBijective _ (reesGrading_zero_bijective J)).toCommRingCatIso.isIso_hom
  have h1 : IsProper (Proj.toSpecZero (reesGrading J)) := inferInstance
  have h2 : IsProper (Spec.map (CommRingCat.ofHom (algebraMap R (reesGrading J 0)))) :=
    inferInstance
  show IsProper (Proj.toSpecZero (reesGrading J) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (reesGrading J 0))))
  infer_instance

end LargeCharacteristic.BlowUp
