import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.LaurentDescent
import LargeCharacteristic.LimitLemma.ExpansionContinuity
import LargeCharacteristic.LimitLemma.CoefficientDescent

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace SepBaseChange

variable {p n : ℕ} (S : Setting.{u} p n) {k₁ : Type u} [Field k₁] (j : S.k →+* k₁)

theorem powerSeriesMap_injective : Function.Injective (PowerSeries.map j) := fun a b h =>
  PowerSeries.ext fun m => j.injective (by rw [← PowerSeries.coeff_map, h, PowerSeries.coeff_map])

def laurentMap : LaurentSeries S.k →+* LaurentSeries k₁ :=
  IsFractionRing.lift (A := PowerSeries S.k) (K := LaurentSeries S.k)
    (g := (algebraMap (PowerSeries k₁) (LaurentSeries k₁)).comp (PowerSeries.map j))
    (by
      rw [RingHom.coe_comp]
      exact (IsFractionRing.injective (PowerSeries k₁) (LaurentSeries k₁)).comp
        (powerSeriesMap_injective S j))

theorem laurentMap_ofPowerSeries (a : PowerSeries S.k) :
    laurentMap S j (HahnSeries.ofPowerSeries ℤ S.k a) =
      HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map j a) :=
  IsFractionRing.lift_algebraMap _ _

theorem laurentMap_algebraMap (a : PowerSeries S.k) :
    laurentMap S j (algebraMap (PowerSeries S.k) (LaurentSeries S.k) a) =
      algebraMap (PowerSeries k₁) (LaurentSeries k₁) (PowerSeries.map j a) :=
  IsFractionRing.lift_algebraMap _ _

theorem exists_prim : ∃ α : S.K', IntermediateField.adjoin (LaurentSeries S.k) {α} = ⊤ ∧
    IsIntegral (PowerSeries S.k) α := by
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element (LaurentSeries S.k) S.K'
  have halg : IsAlgebraic (PowerSeries S.k) α₀ :=
    (IsFractionRing.isAlgebraic_iff (PowerSeries S.k) (LaurentSeries S.k) S.K').2
      (Algebra.IsAlgebraic.isAlgebraic α₀)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  refine ⟨y • α₀, ?_, hy⟩
  have hyK : algebraMap (PowerSeries S.k) S.K' y ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (PowerSeries S.k) (LaurentSeries S.k) S.K']
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hy0)
  rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have e : α₀ = (algebraMap (LaurentSeries S.k) S.K'
      (algebraMap (PowerSeries S.k) (LaurentSeries S.k) y))⁻¹ * (y • α₀) := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, inv_mul_cancel_left₀ hyK]
  have hmem : (algebraMap (LaurentSeries S.k) S.K'
      (algebraMap (PowerSeries S.k) (LaurentSeries S.k) y))⁻¹ * (y • α₀) ∈
        IntermediateField.adjoin (LaurentSeries S.k) {y • α₀} :=
    mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.mem_adjoin_simple_self _ _)
  rw [← e] at hmem
  exact hmem

def prim : S.K' :=
  (exists_prim S).choose

theorem prim_spec : IntermediateField.adjoin (LaurentSeries S.k) {prim S} = ⊤ :=
  (exists_prim S).choose_spec.1

theorem isIntegral_prim_powerSeries : IsIntegral (PowerSeries S.k) (prim S) :=
  (exists_prim S).choose_spec.2

theorem isIntegral_prim : IsIntegral (LaurentSeries S.k) (prim S) :=
  Algebra.IsIntegral.isIntegral _

def minp₁ : Polynomial (LaurentSeries k₁) :=
  (minpoly (LaurentSeries S.k) (prim S)).map (laurentMap S j)

theorem irreducible_minp₁ [Fact p.Prime] [CharP k₁ p] (hj : IsPSeparable p j) :
    Irreducible (minp₁ S j) := by
  let _ : Algebra (LaurentSeries S.k) (LaurentSeries k₁) := (laurentMap S j).toAlgebra
  exact LaurentDescent.irreducible_map hj (laurentMap_ofPowerSeries S j)
    (minpoly.irreducible (isIntegral_prim S)) (minpoly.monic (isIntegral_prim S))

theorem monic_minp₁ : (minp₁ S j).Monic :=
  (minpoly.monic (isIntegral_prim S)).map _

def equivK : AdjoinRoot (minpoly (LaurentSeries S.k) (prim S)) ≃ₐ[LaurentSeries S.k] S.K' :=
  (IntermediateField.adjoinRootEquivAdjoin _ (isIntegral_prim S)).trans
    ((IntermediateField.equivOfEq (prim_spec S)).trans IntermediateField.topEquiv)

theorem eval₂_root :
    (minpoly (LaurentSeries S.k) (prim S)).eval₂
      ((AdjoinRoot.of (minp₁ S j)).comp (laurentMap S j)) (AdjoinRoot.root (minp₁ S j)) = 0 := by
  rw [← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root (minp₁ S j)

def iota : S.K' →+* AdjoinRoot (minp₁ S j) :=
  (AdjoinRoot.lift ((AdjoinRoot.of (minp₁ S j)).comp (laurentMap S j))
    (AdjoinRoot.root (minp₁ S j)) (eval₂_root S j)).comp (equivK S).symm.toRingEquiv.toRingHom

theorem iota_algebraMap_laurent (c : LaurentSeries S.k) :
    iota S j (algebraMap (LaurentSeries S.k) S.K' c) =
      algebraMap (LaurentSeries k₁) (AdjoinRoot (minp₁ S j)) (laurentMap S j c) := by
  simp only [iota, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, AdjoinRoot.algebraMap_eq]
  rw [AdjoinRoot.lift_of]
  rfl

theorem iota_algebraMap (a : PowerSeries S.k) :
    iota S j (algebraMap (PowerSeries S.k) S.K' a) =
      algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) (PowerSeries.map j a) := by
  rw [IsScalarTower.algebraMap_apply (PowerSeries S.k) (LaurentSeries S.k) S.K',
    iota_algebraMap_laurent, laurentMap_algebraMap,
    ← IsScalarTower.algebraMap_apply (PowerSeries k₁) (LaurentSeries k₁)]

theorem iota_comp_algebraMap :
    (iota S j).comp (algebraMap (PowerSeries S.k) S.K') =
      (algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j))).comp (PowerSeries.map j) :=
  RingHom.ext (iota_algebraMap S j)

theorem isIntegral_iota {z : S.K'} (hz : IsIntegral (PowerSeries S.k) z) :
    IsIntegral (PowerSeries k₁) (iota S j z) := by
  obtain ⟨P, hPm, hP⟩ := hz
  refine ⟨P.map (PowerSeries.map j), hPm.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← iota_comp_algebraMap, ← Polynomial.hom_eval₂, hP, map_zero]

section Field

variable [Fact (Irreducible (minp₁ S j))]

instance finiteDimensional_adjoinRoot :
    FiniteDimensional (LaurentSeries k₁) (AdjoinRoot (minp₁ S j)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (minp₁ S j)).ne_zero).finite

theorem isSeparable_adjoinRoot :
    Algebra.IsSeparable (LaurentSeries k₁) (AdjoinRoot (minp₁ S j)) := by
  have hne := (Fact.out : Irreducible (minp₁ S j)).ne_zero
  have h0 : (minpoly (LaurentSeries S.k) (prim S)).Separable :=
    Algebra.IsSeparable.isSeparable (LaurentSeries S.k) (prim S)
  have hsep : (minp₁ S j).Separable := h0.map
  have hroot : IsSeparable (LaurentSeries k₁) (AdjoinRoot.root (minp₁ S j)) := by
    rw [IsSeparable, AdjoinRoot.minpoly_root hne, (monic_minp₁ S j).leadingCoeff, inv_one,
      map_one, mul_one]
    exact hsep
  have htop : IntermediateField.adjoin (LaurentSeries k₁) {AdjoinRoot.root (minp₁ S j)} = ⊤ :=
    IntermediateField.adjoin_root_eq_top _
  have h1 := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (LaurentSeries k₁)
    (AdjoinRoot (minp₁ S j))).2 hroot
  exact Algebra.IsSeparable.of_algHom _ _
    ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
      (IntermediateField.topEquiv (F := LaurentSeries k₁)).symm.toAlgHom)

theorem finrank_adjoinRoot :
    Module.finrank (LaurentSeries k₁) (AdjoinRoot (minp₁ S j)) =
      Module.finrank (LaurentSeries S.k) S.K' := by
  have hne := (Fact.out : Irreducible (minp₁ S j)).ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank]
  show (minp₁ S j).natDegree = _
  rw [minp₁, Polynomial.natDegree_map, ← IntermediateField.adjoin.finrank (isIntegral_prim S),
    prim_spec, IntermediateField.finrank_top']

theorem isParameters_map :
    IsParameters (fun i => MvPowerSeries.map (iota S j) (S.centre.Y i)) := by
  classical
  have hY := S.centre.isParameters
  refine ⟨fun s => ?_, ?_⟩
  · rw [mem_seriesMaximalIdeal, constantCoeff_map,
      mem_seriesMaximalIdeal.1 (hY.mem_maximalIdeal s), map_zero]
  · set A : Matrix (Fin n) (Fin n) S.K' := Matrix.of fun s t => linearPart (S.centre.Y s) t
      with hAdef
    have hA : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hY.linearIndependent
    have hd : IsUnit ((iota S j).mapMatrix A).det := by
      rw [← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det A).1 hA).map _
    have hrows := Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hd)
    convert hrows using 1
    funext s t
    simp [linearPart, hAdef, Matrix.row, coeff_map]

private theorem xi_nonunit_coeff_zero {O E : Type*} [CommRing O] [Field E] [Algebra O E]
    {ξ : E} (hξ : IsIntegral O ξ) (hn : ∀ y : E, IsIntegral O y → ξ * y ≠ 1) :
    ¬ IsUnit ((minpoly O ξ).coeff 0) := by
  rintro ⟨u, hu⟩
  set g := minpoly O ξ with hg
  have h1 : ξ * Polynomial.aeval ξ (Polynomial.divX g) = - algebraMap O E (g.coeff 0) := by
    have h := congrArg (Polynomial.aeval ξ) (Polynomial.X_mul_divX_add g)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hg, minpoly.aeval] at h
    exact eq_neg_of_add_eq_zero_left h
  have hint : IsIntegral O (Polynomial.aeval ξ (Polynomial.divX g)) := by
    have h2 := (Polynomial.aeval (⟨ξ, hξ⟩ : integralClosure O E) (Polynomial.divX g)).2
    rw [mem_integralClosure_iff, Polynomial.aeval_subalgebra_coe] at h2
    exact h2
  refine hn (-(algebraMap O E (↑u⁻¹ : O)) * Polynomial.aeval ξ (Polynomial.divX g))
    ((isIntegral_algebraMap.neg).mul hint) ?_
  rw [mul_left_comm, h1, ← hu, neg_mul_neg, ← map_mul, Units.inv_mul, map_one]

private theorem xi_nonunit_mul_ne_one [Fact p.Prime] {F₀ F₁ : Type*} [Field F₀] [Field F₁]
    [CharP F₀ p] [CharP F₁ p] [IsSepClosed F₀] {j : F₀ →+* F₁} (hj : IsPSeparable p j)
    {E E₁ : Type*} [Field E] [Field E₁] [Algebra (PowerSeries F₀) E] [Algebra (LaurentSeries F₀) E]
    [IsScalarTower (PowerSeries F₀) (LaurentSeries F₀) E] [FiniteDimensional (LaurentSeries F₀) E]
    [Algebra (PowerSeries F₁) E₁] [Algebra (LaurentSeries F₁) E₁]
    [IsScalarTower (PowerSeries F₁) (LaurentSeries F₁) E₁] [FiniteDimensional (LaurentSeries F₁) E₁]
    (φ : LaurentSeries F₀ →+* LaurentSeries F₁)
    (hφ : ∀ a : PowerSeries F₀,
      φ (HahnSeries.ofPowerSeries ℤ F₀ a) = HahnSeries.ofPowerSeries ℤ F₁ (PowerSeries.map j a))
    (ι : E →+* E₁) (hι : ∀ c, ι (algebraMap (LaurentSeries F₀) E c) = algebraMap _ E₁ (φ c))
    {ξ : E} (hξ : IsIntegral (PowerSeries F₀) ξ)
    (hn : ∀ y : E, IsIntegral (PowerSeries F₀) y → ξ * y ≠ 1)
    (y : E₁) (hy : IsIntegral (PowerSeries F₁) y) : ι ξ * y ≠ 1 := by
  intro h
  let _ : Algebra (LaurentSeries F₀) (LaurentSeries F₁) := φ.toAlgebra
  have hξK : IsIntegral (LaurentSeries F₀) ξ := hξ.tower_top
  have hfO : minpoly (LaurentSeries F₀) ξ =
      (minpoly (PowerSeries F₀) ξ).map (algebraMap (PowerSeries F₀) (LaurentSeries F₀)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (LaurentSeries F₀) hξ
  have hirr : Irreducible ((minpoly (LaurentSeries F₀) ξ).map φ) :=
    LaurentDescent.irreducible_map hj hφ (minpoly.irreducible hξK) (minpoly.monic hξK)
  have hroot : Polynomial.aeval (ι ξ) ((minpoly (LaurentSeries F₀) ξ).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (LaurentSeries F₁) E₁).comp φ =
        ι.comp (algebraMap (LaurentSeries F₀) E) :=
      RingHom.ext fun c => (hι c).symm
    rw [hc, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hmin : (minpoly (LaurentSeries F₀) ξ).map φ = minpoly (LaurentSeries F₁) (ι ξ) :=
    minpoly.eq_of_irreducible_of_monic hirr hroot ((minpoly.monic hξK).map φ)
  have hint₁ : IsIntegral (LaurentSeries F₁) (ι ξ) := Algebra.IsIntegral.isIntegral _
  have hcoeff : (minpoly (LaurentSeries F₁) (ι ξ)).coeff 0 =
      algebraMap (PowerSeries F₁) (LaurentSeries F₁)
        (PowerSeries.map j ((minpoly (PowerSeries F₀) ξ).coeff 0)) := by
    rw [← hmin, Polynomial.coeff_map, hfO, Polynomial.coeff_map, LaurentSeries.coe_algebraMap, hφ,
      LaurentSeries.coe_algebraMap]
  have hnorm : Algebra.norm (LaurentSeries F₁) (ι ξ) =
      algebraMap (PowerSeries F₁) (LaurentSeries F₁)
        (((-1) ^ (IntermediateField.adjoin.powerBasis hint₁).dim *
          PowerSeries.map j ((minpoly (PowerSeries F₀) ξ).coeff 0)) ^
          Module.finrank (IntermediateField.adjoin (LaurentSeries F₁) {ι ξ}) E₁) := by
    rw [Algebra.norm_eq_norm_adjoin, ← IntermediateField.adjoin.powerBasis_gen hint₁,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      IntermediateField.adjoin.powerBasis_gen hint₁, IntermediateField.minpoly_gen, hcoeff,
      map_pow, map_mul, map_pow, map_neg, map_one]
  obtain ⟨t, ht⟩ :=
    IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm (LaurentSeries F₁) hy)
  have hprod := congrArg (Algebra.norm (LaurentSeries F₁)) h
  rw [map_mul, map_one, hnorm, ← ht, ← map_mul,
    ← map_one (algebraMap (PowerSeries F₁) (LaurentSeries F₁))] at hprod
  have hu := isUnit_of_mul_isUnit_left
    ((IsFractionRing.injective (PowerSeries F₁) (LaurentSeries F₁) hprod).symm ▸ isUnit_one)
  have hr : Module.finrank (IntermediateField.adjoin (LaurentSeries F₁) {ι ξ}) E₁ ≠ 0 :=
    Module.finrank_pos.ne'
  have hue := isUnit_of_mul_isUnit_right ((isUnit_pow_iff hr).1 hu)
  apply xi_nonunit_coeff_zero hξ hn
  rw [PowerSeries.isUnit_iff_constantCoeff] at hue ⊢
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at hue
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, map_zero] at hue
  exact not_isUnit_zero hue

theorem xi_nonunit [Fact p.Prime] [CharP k₁ p] (hj : IsPSeparable p j) (i : Fin n)
    (y : AdjoinRoot (minp₁ S j)) (hy : IsIntegral (PowerSeries k₁) y) :
    iota S j (S.xi i) * y ≠ 1 :=
  xi_nonunit_mul_ne_one hj (laurentMap S j) (laurentMap_ofPowerSeries S j) (iota S j)
    (iota_algebraMap_laurent S j) (S.xi_isIntegral i) (S.xi_nonunit i) y hy

def newSetting [Fact p.Prime] [CharP k₁ p] [IsSepClosed k₁] (hj : IsPSeparable p j) :
    Setting.{u} p n :=
  haveI := isSeparable_adjoinRoot S j
  { k := k₁
    K' := AdjoinRoot (minp₁ S j)
    xi := fun i => iota S j (S.xi i)
    xi_isIntegral := fun i => isIntegral_iota S j (S.xi_isIntegral i)
    xi_nonunit := xi_nonunit S j hj
    centre := ⟨fun i => MvPowerSeries.map (iota S j) (S.centre.Y i), S.centre.w,
      isParameters_map S j, S.centre.nonneg⟩ }

end Field

section NewSetting

variable [Fact (Irreducible (minp₁ S j))] [Fact p.Prime] [CharP k₁ p] [IsSepClosed k₁]

theorem io_newSetting (hj : IsPSeparable p j) (g : S.Lam) :
    (newSetting S j hj).io (MvPowerSeries.map (PowerSeries.map j) g) =
      MvPowerSeries.map (iota S j) (S.io g) := by
  set S₁ := newSetting S j hj with hS₁
  have hdvr := S₁.integralClosure_isDiscreteValuationRing.1
  have hexp := S₁.io_isExpansion
  have hexp0 := S.io_isExpansion
  let φ : MvPowerSeries (Fin n) (PowerSeries S.k) →+* MvPowerSeries (Fin n) S₁.K' :=
    S₁.io.comp (MvPowerSeries.map (PowerSeries.map j))
  let ψ : MvPowerSeries (Fin n) (PowerSeries S.k) →+* MvPowerSeries (Fin n) S₁.K' :=
    (MvPowerSeries.map (iota S j)).comp S.io
  have hζ : ∀ i, IsIntegral (PowerSeries S₁.k) (S₁.xi i) := S₁.xi_isIntegral
  have hφX : ∀ i, φ (X i) = C (S₁.xi i) + X i := by
    intro i
    simp only [φ, RingHom.comp_apply, MvPowerSeries.map_X]
    exact hexp.apply_X i
  have hψX : ∀ i, ψ (X i) = C (S₁.xi i) + X i := by
    intro i
    show MvPowerSeries.map (iota S j) (S.io (X i)) = _
    rw [hexp0.apply_X i, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  have hC : ∀ a, φ (C a) = ψ (C a) := by
    intro a
    have h1 : S₁.io (C (PowerSeries.map j a)) =
        C (algebraMap (PowerSeries S₁.k) S₁.K' (PowerSeries.map j a)) := hexp.apply_C _
    show S₁.io (MvPowerSeries.map (PowerSeries.map j) (C a)) =
      MvPowerSeries.map (iota S j) (S.io (C a))
    rw [MvPowerSeries.map_C]
    erw [h1]
    rw [hexp0.apply_C, MvPowerSeries.map_C, iota_algebraMap]
    rfl
  have hφ : ∀ g e, IsIntegral (PowerSeries S₁.k) (coeff e (φ g)) := fun g e =>
    hexp.isIntegral_coeff _ e
  have hψ : ∀ g e, IsIntegral (PowerSeries S₁.k) (coeff e (ψ g)) := by
    intro g e
    have h1 := isIntegral_iota S j (hexp0.isIntegral_coeff g e)
    have h2 : coeff e (ψ g) = iota S j (coeff e (S.io g)) := by
      show coeff e (MvPowerSeries.map (iota S j) (S.io g)) = _
      rw [coeff_map]
    rw [h2]
    exact h1
  have htop : ExpansionContinuity.zetaIdeal (O := PowerSeries S₁.k) S₁.xi hζ ≠ ⊤ := by
    intro h
    have hle : ExpansionContinuity.zetaIdeal (O := PowerSeries S₁.k) S₁.xi hζ ≤
        IsLocalRing.maximalIdeal (integralClosure (PowerSeries S₁.k) S₁.K') := by
      rw [ExpansionContinuity.zetaIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      exact S₁.xi_nonunit i v.1 v.2 (congrArg Subtype.val hv)
    rw [h, top_le_iff] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle
  have key := ExpansionContinuity.eq_of_agree φ ψ S₁.xi hζ hφX hψX hC hφ hψ htop
  exact congrArg (fun F => F g) key

private theorem map_Fbar_le_centre {K₀ K₂ : Type*} [Field K₀] [Field K₂] (ι : K₀ →+* K₂)
    (C₀ : Centre (Fin n) K₀) (C₂ : Centre (Fin n) K₂)
    (hY : ∀ i, C₂.Y i = MvPowerSeries.map ι (C₀.Y i)) (hw : C₂.w = C₀.w) (a : ℝ) :
    Ideal.map (MvPowerSeries.map ι) (C₀.ideal a) ≤ C₂.ideal a := by
  rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨b, hw ▸ hb, ?_⟩
  simp only [familyMonomial, map_prod, map_pow, hY]

theorem map_Fbar_le (hj : IsPSeparable p j) (a : ℝ) :
    Ideal.map (MvPowerSeries.map j) (S.Fbar a) ≤ (newSetting S j hj).Fbar a := by
  have hred : ∀ g : S.Lam, MvPowerSeries.map j (S.red g) =
      MvPowerSeries.map (PowerSeries.constantCoeff (R := k₁))
        (MvPowerSeries.map (PowerSeries.map j) g) := by
    intro g
    ext e
    simp only [Setting.red, coeff_map]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  refine Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap fun g hg => ?_)
  show MvPowerSeries.map j (S.red g) ∈ (newSetting S j hj).Fbar a
  rw [hred]
  have h2 : (newSetting S j hj).io (MvPowerSeries.map (PowerSeries.map j) g) ∈
      (newSetting S j hj).centre.ideal a := by
    rw [io_newSetting S j hj g]
    exact map_Fbar_le_centre (iota S j) S.centre (newSetting S j hj).centre (fun i => rfl) rfl a
      (Ideal.mem_map_of_mem _ hg)
  exact Ideal.mem_map_of_mem (newSetting S j hj).red (show _ ∈ (newSetting S j hj).idealL a from h2)

end NewSetting

end SepBaseChange

end LimitLemma

end LargeCharacteristic

end
