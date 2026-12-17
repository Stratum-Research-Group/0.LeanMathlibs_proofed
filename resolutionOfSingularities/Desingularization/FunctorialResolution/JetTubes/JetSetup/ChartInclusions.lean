import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.Defs
import Desingularization.SemistableReduction.SeriesFamilies.IntegrallyClosedPolynomialAdjoin
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
open scoped Pointwise

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def coordAlgebra : Subalgebra k S.AmbientFunctionField := Algebra.adjoin k (Set.range S.ambientCoordinate)

def coordAlgebraAway : Subalgebra k S.AmbientFunctionField :=
  Algebra.adjoin k (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹})

private theorem algebraMap_injective_aux :
    Function.Injective (algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField) :=
  IsFractionRing.injective (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k)
    (FractionRing (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k))

private theorem algebraMap_eq_aeval_aux (p : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    algebraMap _ S.AmbientFunctionField p = MvPolynomial.aeval S.ambientCoordinate p := by
  have h : IsScalarTower.toAlgHom k (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField =
      MvPolynomial.aeval S.ambientCoordinate :=
    MvPolynomial.algHom_ext fun v => by
      rw [IsScalarTower.toAlgHom_apply, MvPolynomial.aeval_X, ambientCoordinate]
  rw [← IsScalarTower.toAlgHom_apply k, h]

private theorem le_away_aux {F : Type u} [Field F] [Algebra k F] (R : Subalgebra k F) (f : F) :
    R ≤ away R f := fun x hx => by
  rw [away]; exact Algebra.subset_adjoin (Or.inl hx)

private theorem inv_mem_away_aux {F : Type u} [Field F] [Algebra k F] (R : Subalgebra k F) (f : F) :
    f⁻¹ ∈ away R f := by
  rw [away]; exact Algebra.subset_adjoin (Or.inr rfl)

private theorem away_le_aux {F : Type u} [Field F] [Algebra k F] {R T : Subalgebra k F} {f : F}
    (h : R ≤ T) (hf : f⁻¹ ∈ T) : away R f ≤ T := by
  rw [away, Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact h hx
  · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hf

private theorem le_normalization_aux {F : Type u} [Field F] [Algebra k F] (R : Subalgebra k F) :
    R ≤ LogRegularModels.normalization R := fun x hx => by
  rw [LogRegularModels.normalization]
  exact Algebra.subset_adjoin (show IsIntegral R x from isIntegral_algebraMap (x := (⟨x, hx⟩ : R)))

private theorem normalization_le_aux {F : Type u} [Field F] [Algebra k F] {R T : Subalgebra k F}
    (h : R ≤ T) (hT : IsNormal T) : LogRegularModels.normalization R ≤ T := by
  rw [LogRegularModels.normalization, Algebra.adjoin_le_iff]
  intro x hx
  have hx' : IsIntegral R x := hx
  obtain ⟨p, hpm, hp⟩ := hx'
  refine hT x ⟨p.map (Subalgebra.inclusion h).toRingHom, hpm.map _, ?_⟩
  have hcomp : (algebraMap T F).comp (Subalgebra.inclusion h).toRingHom = algebraMap R F :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, hcomp]
  exact hp

private theorem le_normalizedBlowupChart_aux {F : Type u} [Field F] [Algebra k F] (R : Subalgebra k F)
    (X : Set F) (s : F) : R ≤ SemistableReduction.BirationalAlgebra.normalizedBlowupChart R X s := fun x hx => by
  rw [SemistableReduction.BirationalAlgebra.normalizedBlowupChart]
  exact le_normalization_aux _ (Algebra.subset_adjoin (Or.inl hx))

private theorem div_mem_normalizedBlowupChart_aux {F : Type u} [Field F] [Algebra k F] (R : Subalgebra k F)
    {X : Set F} (s : F) {x : F} (hx : x ∈ X) : x / s ∈ SemistableReduction.BirationalAlgebra.normalizedBlowupChart R X s := by
  rw [SemistableReduction.BirationalAlgebra.normalizedBlowupChart]
  exact le_normalization_aux _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))

private theorem normalizedBlowupChart_le_aux {F : Type u} [Field F] [Algebra k F] {R T : Subalgebra k F}
    {X : Set F} {s : F} (h : R ≤ T) (hX : ∀ x ∈ X, x / s ∈ T) (hT : IsNormal T) :
    SemistableReduction.BirationalAlgebra.normalizedBlowupChart R X s ≤ T := by
  rw [SemistableReduction.BirationalAlgebra.normalizedBlowupChart]
  refine normalization_le_aux ?_ hT
  rw [Algebra.adjoin_le_iff]
  rintro y (hy | ⟨x, hx, rfl⟩)
  · exact h hy
  · exact hX x hx

private theorem exists_pow_mul_mem_of_mem_away_aux {F : Type u} [Field F] [Algebra k F] {R : Subalgebra k F}
    {t : F} (ht : t ∈ R) (ht0 : t ≠ 0) {x : F} (hx : x ∈ away R t) :
    ∃ n : ℕ, ∀ m, n ≤ m → t ^ m * x ∈ R := by
  rw [away] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, fun m _ => R.mul_mem (R.pow_mem ht m) hx⟩
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      refine ⟨1, fun m hm => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [pow_add, pow_one, mul_comm t, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
      exact R.pow_mem ht j
  | algebraMap r => exact ⟨0, fun m _ => R.mul_mem (R.pow_mem ht m) (R.algebraMap_mem r)⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, fun m hm => by
      rw [mul_add]
      exact R.add_mem (ha m (le_of_max_le_left hm)) (hb m (le_of_max_le_right hm))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, fun m hm => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e : t ^ (a + b + j) * (x * y) = (t ^ (a + j) * x) * (t ^ b * y) := by ring
    rw [e]
    exact R.mul_mem (ha _ (Nat.le_add_right _ _)) (hb _ le_rfl)

private theorem isNormal_away_aux {F : Type u} [Field F] [Algebra k F] {R : Subalgebra k F}
    (hR : ∀ x : F, IsIntegral R x → x ∈ R) {t : F} (ht : t ∈ R) (ht0 : t ≠ 0) :
    IsNormal (away R t) := by
  intro x hx
  obtain ⟨p, hpm, hp⟩ := hx
  have hle : R ≤ away R t := le_away_aux R t
  choose f hf using fun i => exists_pow_mul_mem_of_mem_away_aux ht ht0 (p.coeff i).2
  obtain ⟨N, hN⟩ : ∃ N, ∀ i ≤ p.natDegree, f i ≤ N :=
    ⟨(Finset.range (p.natDegree + 1)).sup f, fun i hi =>
      Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  obtain ⟨s, hs⟩ : ∃ s : away R t, (s : F) = t ^ N := ⟨⟨t ^ N, hle (R.pow_mem ht N)⟩, rfl⟩
  have hq : Polynomial.aeval ((algebraMap (away R t) F) s * x) (p.scaleRoots s) = 0 :=
    Polynomial.scaleRoots_aeval_eq_zero (by rwa [Polynomial.aeval_def])
  have hcoeff : ∀ i, (((p.scaleRoots s).coeff i : away R t) : F) ∈ R := by
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i p.natDegree with hi | hi
    · have h1 : f i ≤ N * (p.natDegree - i) :=
        (hN i hi.le).trans (Nat.le_mul_of_pos_right N (by omega))
      have h3 : ((p.coeff i * s ^ (p.natDegree - i) : away R t) : F) =
          t ^ (N * (p.natDegree - i)) * (p.coeff i : F) := by
        rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hs, pow_mul, mul_comm]
      rw [h3]
      exact hf i _ h1
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases hi.lt_or_eq with hi | hi
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi]; exact R.zero_mem
      · rw [← hi, hpm.coeff_natDegree]; exact R.one_mem
  let g : R →+* away R t := (Subalgebra.inclusion hle).toRingHom
  have hlift : p.scaleRoots s ∈ Polynomial.lifts g := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hcoeff n⟩, Subtype.ext rfl⟩
  obtain ⟨q, hqmap, -, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff s).mpr hpm)
  have hint : IsIntegral R (t ^ N * x) := by
    refine ⟨q, hqm, ?_⟩
    have hcomp : (algebraMap (away R t) F).comp g = algebraMap R F := RingHom.ext fun _ => rfl
    rw [← hcomp, ← Polynomial.eval₂_map, hqmap, ← Polynomial.aeval_def, ← hs]
    exact hq
  have hx : x = (t ^ N * x) * (t⁻¹) ^ N := by
    rw [mul_comm (t ^ N) x, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, mul_one]
  rw [hx]
  exact (away R t).mul_mem (hle (hR _ hint)) ((away R t).pow_mem (inv_mem_away_aux R t) N)

theorem coord_ne_zero (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.ambientCoordinate v ≠ 0 := by
  rw [ambientCoordinate, Ne, map_eq_zero_iff _ (algebraMap_injective_aux S)]
  exact MvPolynomial.X_ne_zero v

theorem coordT_ne_zero : S.tCoordinate ≠ 0 := by
  rw [tCoordinate]
  exact S.coord_ne_zero _

theorem algebraMap_mem_coordAlgebra (p : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    algebraMap _ S.AmbientFunctionField p ∈ S.coordAlgebra := by
  rw [algebraMap_eq_aeval_aux, coordAlgebra, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem coordT_mem_coordAlgebra : S.tCoordinate ∈ S.coordAlgebra := by
  rw [tCoordinate, coordAlgebra]
  exact Algebra.subset_adjoin (Set.mem_range_self _)

theorem coordAlgebra_le_coordAlgebraAway : S.coordAlgebra ≤ S.coordAlgebraAway := by
  rw [coordAlgebra, coordAlgebraAway]
  exact Algebra.adjoin_mono Set.subset_union_left

theorem inv_coordT_mem_coordAlgebraAway : S.tCoordinate⁻¹ ∈ S.coordAlgebraAway := by
  rw [coordAlgebraAway, tCoordinate]
  exact Algebra.subset_adjoin (Or.inr rfl)

theorem coordAlgebraAway_eq_away : S.coordAlgebraAway = Desingularization.SemistableReduction.BirationalAlgebra.away S.coordAlgebra S.tCoordinate := by
  apply le_antisymm
  · rw [coordAlgebraAway, Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact le_away_aux _ _ (by rw [coordAlgebra]; exact Algebra.subset_adjoin hx)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, ← tCoordinate]
      exact inv_mem_away_aux _ _
  · exact away_le_aux S.coordAlgebra_le_coordAlgebraAway S.inv_coordT_mem_coordAlgebraAway

theorem coordAlgebra_isIntegrallyClosed : IsIntegrallyClosed S.coordAlgebra := by
  have hinj : Function.Injective (MvPolynomial.aeval (R := k) S.ambientCoordinate) := by
    intro p q h
    apply algebraMap_injective_aux S
    rwa [algebraMap_eq_aeval_aux, algebraMap_eq_aeval_aux]
  have h1 : (MvPolynomial.aeval (R := k) S.ambientCoordinate).range = S.coordAlgebra := by
    rw [coordAlgebra, Algebra.adjoin_range_eq_range_aeval]
  haveI : IsIntegrallyClosed (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :=
    SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.isIntegrallyClosed_mvPolynomial k _
  exact IsIntegrallyClosed.of_equiv ((AlgEquiv.ofInjective _ hinj).trans (Subalgebra.equivOfEq _ _ h1)).toRingEquiv

private theorem exists_div_aux (z : S.AmbientFunctionField) :
    ∃ a ∈ S.coordAlgebra, ∃ b ∈ S.coordAlgebra, b ≠ 0 ∧ z = a / b := by
  obtain ⟨p, q, hq, hz⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k)
    (K := FractionRing (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k)) z
  exact ⟨_, S.algebraMap_mem_coordAlgebra p, _, S.algebraMap_mem_coordAlgebra q,
    (map_ne_zero_iff _ (algebraMap_injective_aux S)).mpr (nonZeroDivisors.ne_zero hq), hz.symm⟩

theorem coordAlgebraAway_normal : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal S.coordAlgebraAway := by
  haveI := S.coordAlgebra_isIntegrallyClosed
  rw [S.coordAlgebraAway_eq_away]
  exact isNormal_away_aux
    (SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.mem_of_isIntegral_of_isIntegrallyClosed _
      (exists_div_aux S))
    S.coordT_mem_coordAlgebra S.coordT_ne_zero

theorem baseAlgebra_le_coordAlgebraAway : S.baseAlgebra ≤ S.coordAlgebraAway := by
  rw [baseAlgebra, Algebra.adjoin_le_iff]
  rintro x (hx | ⟨p, -, rfl⟩)
  · exact S.coordAlgebra_le_coordAlgebraAway (by rw [coordAlgebra]; exact Algebra.subset_adjoin hx)
  · have h1 : S.baseEmbedding p ∈ S.coordAlgebraAway := by
      apply S.coordAlgebra_le_coordAlgebraAway
      rw [baseEmbedding, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
      exact S.algebraMap_mem_coordAlgebra _
    show S.baseEmbedding p / S.tCoordinate ^ S.M ∈ S.coordAlgebraAway
    rw [div_eq_mul_inv, ← inv_pow]
    exact S.coordAlgebraAway.mul_mem h1 (S.coordAlgebraAway.pow_mem S.inv_coordT_mem_coordAlgebraAway _)

theorem coord_mem_coordSubring (v) : S.ambientCoordinate v ∈ S.normalizedBaseAlgebra := by
  rw [normalizedBaseAlgebra]
  exact le_normalization_aux _ (by rw [baseAlgebra]; exact Algebra.subset_adjoin (Or.inl ⟨v, rfl⟩))

namespace PatchAtlas

variable {S} (D : S.PatchAtlas)

private theorem normalizedBaseAlgebra_le_patchRing_aux (a : Fin D.numPatches) :
    S.normalizedBaseAlgebra ≤ D.patchRing a := by
  rw [patchRing]
  exact (le_away_aux _ _).trans (le_away_aux _ _)

private theorem coordT_mem_patchRing_aux (a : Fin D.numPatches) : S.tCoordinate ∈ D.patchRing a :=
  normalizedBaseAlgebra_le_patchRing_aux D a (by rw [tCoordinate]; exact S.coord_mem_coordSubring _)

theorem inv_h_mem_initialChart (a : Fin D.numPatches) : (D.firstDenominator a)⁻¹ ∈ D.patchRing a := by
  rw [patchRing]
  exact le_away_aux _ _ (inv_mem_away_aux _ _)

theorem inv_b_mem_initialChart (a : Fin D.numPatches) : (D.secondDenominator a)⁻¹ ∈ D.patchRing a := by
  rw [patchRing]
  exact inv_mem_away_aux _ _

theorem initialChart_le_centerChart (a : Fin D.numPatches) : D.patchRing a ≤ D.blowupChart a := by
  rw [blowupChart]
  exact le_normalizedBlowupChart_aux _ _ _

theorem centerChart_le_blowupChart (i : D.ChartIndex) : D.blowupChart i.1 ≤ D.secondBlowupChart i := by
  rw [secondBlowupChart]
  exact le_normalizedBlowupChart_aux _ _ _

theorem blowupChart_le_chart (i : D.ChartIndex) : D.secondBlowupChart i ≤ D.affineChart i := by
  rw [affineChart]
  exact le_away_aux _ _

theorem initialChart_le_chart (i : D.ChartIndex) : D.patchRing i.1 ≤ D.affineChart i := by
  exact ((D.initialChart_le_centerChart i.1).trans (D.centerChart_le_blowupChart i)).trans (D.blowupChart_le_chart i)

theorem coord_mem_chart (i : D.ChartIndex) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.ambientCoordinate v ∈ D.affineChart i := by
  exact D.initialChart_le_chart i (normalizedBaseAlgebra_le_patchRing_aux D i.1 (S.coord_mem_coordSubring v))

theorem div_mem_blowupChart (i : D.ChartIndex) {x : S.AmbientFunctionField} (hx : x ∈ D.productSet i.1) :
    x / (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2) ∈ D.secondBlowupChart i := by
  rw [secondBlowupChart]
  exact div_mem_normalizedBlowupChart_aux _ _ hx

variable {D} (hG : D.IsAdmissible)
include hG

namespace IsAdmissible

theorem generators_subset_initialChart (a : Fin D.numPatches) : D.centerSet a ⊆ D.patchRing a := by
  rw [centerSet]
  rintro x (hx | ⟨i, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hx]
    exact (D.patchRing a).pow_mem (coordT_mem_patchRing_aux D a) _
  · exact hG.centerGenerator_mem a i

theorem selectedNumerator_mem_centerChart (a : Fin D.numPatches) (e) : D.mixedGenerator a e ∈ D.blowupChart a := by
  rw [mixedGenerator]
  rcases e with e | j
  · exact hG.weightedFittingGenerator_mem a e
  · exact (D.blowupChart a).mul_mem
      ((D.blowupChart a).pow_mem (D.initialChart_le_centerChart a (coordT_mem_patchRing_aux D a)) _)
      (hG.fittingGenerator_mem a j)

theorem selectedNumerator_ne_zero (a : Fin D.numPatches) (e) : D.mixedGenerator a e ≠ 0 := by
  rw [mixedGenerator]
  rcases e with e | j
  · exact hG.weightedFittingGenerator_ne_zero a e
  · exact mul_ne_zero (pow_ne_zero _ S.coordT_ne_zero) (hG.fittingGenerator_ne_zero a j)

theorem productSet_subset_centerChart (a : Fin D.numPatches) : D.productSet a ⊆ D.blowupChart a := by
  rw [productSet]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  refine (D.blowupChart a).mul_mem ?_ ?_
  · rw [fittingSet] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hG.fittingGenerator_mem a j
  · rw [mixedSet] at hy
    rcases hy with hy | ⟨u, hu, w, hw, rfl⟩
    · rw [weightedFittingSet] at hy
      obtain ⟨e, rfl⟩ := hy
      exact hG.weightedFittingGenerator_mem a e
    · rw [Set.mem_singleton_iff] at hu
      rw [fittingSet] at hw
      obtain ⟨j, rfl⟩ := hw
      rw [hu]
      exact (D.blowupChart a).mul_mem
        ((D.blowupChart a).pow_mem (D.initialChart_le_centerChart a (coordT_mem_patchRing_aux D a)) _)
        (hG.fittingGenerator_mem a j)

variable {R₀ : Subalgebra k S.AmbientFunctionField} (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R₀) (hB : S.coordAlgebraAway ≤ R₀)
include hN hB

theorem coordSubring_le : S.normalizedBaseAlgebra ≤ R₀ := by
  rw [normalizedBaseAlgebra]
  exact normalization_le_aux (S.baseAlgebra_le_coordAlgebraAway.trans hB) hN

theorem initialChart_le (a : Fin D.numPatches) (hh : (D.firstDenominator a)⁻¹ ∈ R₀ ∧ (D.secondDenominator a)⁻¹ ∈ R₀) : D.patchRing a ≤ R₀ := by
  rw [patchRing]
  exact away_le_aux (away_le_aux (hG.coordSubring_le hN hB) hh.1) hh.2

theorem centerChart_le (a : Fin D.numPatches) (hh : (D.firstDenominator a)⁻¹ ∈ R₀ ∧ (D.secondDenominator a)⁻¹ ∈ R₀) : D.blowupChart a ≤ R₀ := by
  rw [blowupChart]
  refine normalizedBlowupChart_le_aux (hG.initialChart_le hN hB a hh) (fun x hx => ?_) hN
  rw [div_eq_mul_inv, ← inv_pow]
  exact R₀.mul_mem (hG.initialChart_le hN hB a hh (hG.generators_subset_initialChart a hx))
    (R₀.pow_mem (hB S.inv_coordT_mem_coordAlgebraAway) _)

theorem blowupChart_le (i : D.ChartIndex) (hh : (D.firstDenominator i.1)⁻¹ ∈ R₀ ∧ (D.secondDenominator i.1)⁻¹ ∈ R₀)
    (hg : (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹ ∈ R₀) : D.secondBlowupChart i ≤ R₀ := by
  rw [secondBlowupChart]
  refine normalizedBlowupChart_le_aux (hG.centerChart_le hN hB i.1 hh) (fun x hx => ?_) hN
  rw [div_eq_mul_inv]
  exact R₀.mul_mem (hG.centerChart_le hN hB i.1 hh (hG.productSet_subset_centerChart i.1 hx)) hg

theorem chart_le (i : D.ChartIndex) (hh : (D.firstDenominator i.1)⁻¹ ∈ R₀ ∧ (D.secondDenominator i.1)⁻¹ ∈ R₀)
    (hg : (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹ ∈ R₀) : D.affineChart i ≤ R₀ := by
  rw [affineChart]
  refine away_le_aux (hG.blowupChart_le hN hB i hh hg) ?_
  have hf0 := hG.fittingGenerator_ne_zero i.1 i.2.1
  have hm0 := hG.selectedNumerator_ne_zero i.1 i.2.2
  have ht0 := S.coordT_ne_zero
  have hm : D.mixedGenerator i.1 i.2.2 ∈ R₀ :=
    hG.centerChart_le hN hB i.1 hh (hG.selectedNumerator_mem_centerChart i.1 i.2.2)
  have e : (D.chartRatio i)⁻¹ = D.mixedGenerator i.1 i.2.2 * D.mixedGenerator i.1 i.2.2 *
      (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹ * (S.tCoordinate ^ S.M)⁻¹ := by
    rw [chartRatio]
    field_simp
  rw [e]
  rw [← inv_pow]
  exact R₀.mul_mem (R₀.mul_mem (R₀.mul_mem hm hm) hg) (R₀.pow_mem (hB S.inv_coordT_mem_coordAlgebraAway) _)

end IsAdmissible

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
