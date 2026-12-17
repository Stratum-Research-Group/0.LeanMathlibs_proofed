import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModel
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k)

private theorem stalkToField_mem {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X k K) (x : X)
    (a : X.presheaf.stalk x) : stalkToField M' x a ∈ M'.stalkSubalgebra x := by
  unfold Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel.stalkSubalgebra
  exact Algebra.subset_adjoin ⟨a, rfl⟩

private theorem stalkSubalgebra_le {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X k K) (x : X)
    (L : Subalgebra k K) (h : ∀ a, stalkToField M' x a ∈ L) : M'.stalkSubalgebra x ≤ L := by
  unfold Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel.stalkSubalgebra
  exact Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h a)

private theorem stalkToField_surj {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X k K) (x : X)
    {f : K} (hf : f ∈ M'.stalkSubalgebra x) : ∃ a, stalkToField M' x a = f :=
  ⟨(stalkEquivStalkSubalgebra M' x).symm ⟨f, hf⟩,
    congrArg Subtype.val ((stalkEquivStalkSubalgebra M' x).apply_symm_apply ⟨f, hf⟩)⟩

theorem dominates_normalizationModel (x' : Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) : _root_.Desingularization.LogRegularModels.Dominates ((Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x') (M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')) := by
  have key := stalkToField_normalizationModel_stalkMap M hNF x'
  have hle : M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x') ≤
      (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x' := by
    refine stalkSubalgebra_le M _ _ (fun a => ?_)
    rw [← key a]
    exact stalkToField_mem _ _ _
  refine ⟨hle, ?_⟩
  rintro f ⟨hf, hnu⟩
  obtain ⟨a, rfl⟩ := stalkToField_surj M _ hf
  refine ⟨hle hf, ?_⟩
  rw [isUnit_stalkToField_iff] at hnu
  rw [← key a, isUnit_stalkToField_iff]
  exact fun hu => hnu (isUnit_of_map_unit _ a hu)

private theorem sectionsToField_mem {x : S} {U : S.Opens} (hx : x ∈ U) (m : Γ(S, U)) :
    Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField M
      (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx) m ∈
      M.stalkSubalgebra x := by
  rw [← stalkToField_germ M hx m]
  exact stalkToField_mem M x _

theorem integral_mem_stalkSubalgebra_normalization {x : S} {U : S.Opens} (hx : x ∈ U) (w : K)
    (hw : letI := (Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField M (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx)).toAlgebra; IsIntegral Γ(S, U) w) : IsIntegral (M.stalkSubalgebra x) w := by
  letI := (Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField M (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx)).toAlgebra
  have hw' : _root_.IsIntegral Γ(S, U) w := hw
  obtain ⟨p, hp, hev⟩ := hw'
  let f : Γ(S, U) →+* M.stalkSubalgebra x :=
    (Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField M
      (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx)).codRestrict
      (M.stalkSubalgebra x) (sectionsToField_mem M hx)
  refine ⟨p.map f, hp.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hev

theorem exists_unit_mul_eq_sectionsToField {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (z : K) (hz : IsIntegral (M.stalkSubalgebra x) z) :
    ∃ m : Γ(S, U), IsUnit ((S.presheaf.germ U x hx).hom m) ∧
      ∃ b : Γ(Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S, Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ⁻¹ᵁ U), Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField M (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx) m * z = Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_normalization_mem_preimage (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx)) b := by
  obtain ⟨x₀, rfl⟩ : ∃ x₀ : U, (x₀ : S) = x := ⟨⟨x, hx⟩, rfl⟩
  have hne := Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx
  letI : Algebra Γ(S, U) K := (Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField M hne).toAlgebra
  letI : Algebra (S.presheaf.stalk (x₀ : S)) K := (stalkToField M (x₀ : S)).toAlgebra
  haveI := hU.isLocalization_stalk x₀
  haveI : IsScalarTower Γ(S, U) (S.presheaf.stalk (x₀ : S)) K :=
    IsScalarTower.of_algebraMap_eq (fun m => (stalkToField_germ M hx m).symm)
  have hz' : _root_.IsIntegral (S.presheaf.stalk (x₀ : S)) z := by
    obtain ⟨p, hp, hev⟩ := hz
    let e := stalkEquivStalkSubalgebra M (x₀ : S)
    refine ⟨p.map e.symm.toRingHom, hp.map _, ?_⟩
    have hfg : (algebraMap (S.presheaf.stalk (x₀ : S)) K).comp e.symm.toRingHom =
        algebraMap (M.stalkSubalgebra (x₀ : S)) K :=
      RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)
    rw [Polynomial.eval₂_map, hfg]
    exact hev
  obtain ⟨m, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (hU.primeIdealOf x₀).asIdeal.primeCompl z hz'
  refine ⟨(m : Γ(S, U)), IsLocalization.map_units (S.presheaf.stalk (x₀ : S)) m, ?_⟩
  obtain ⟨b, hb⟩ := exists_sectionsToField_normalizationModel_eq_of_isIntegral M hNF hne hU _ hint
  refine ⟨b, ?_⟩
  rw [hb, Submonoid.smul_def, Algebra.smul_def]
  rfl

theorem isUnitIn_sectionsToField_of_isUnit_germ {x' : Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S} {U : S.Opens} (hx' : Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x' ∈ U) (m : Γ(S, U))
    (hm : IsUnit ((S.presheaf.germ U (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x') hx').hom m)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn ((Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x') (Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField M (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx') m) := by
  have h1 := (isUnit_stalkToField_iff (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) (x := x')
    ((Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S).stalkMap x'
      ((S.presheaf.germ U _ hx').hom m))).mpr
    (hm.map (ConcreteCategory.hom ((Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S).stalkMap x')))
  rwa [stalkToField_normalizationModel_stalkMap, stalkToField_germ] at h1

theorem sectionsToField_mem_stalkSubalgebra {x' : Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S} {W : (Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).Opens} (hx' : x' ∈ W) (b : Γ(Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S, W)) :
    Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hx') b ∈ (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x' := by
  rw [← stalkToField_germ (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) hx' b]
  exact stalkToField_mem _ _ _

private theorem stalkToField_comp_symm {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X k K) (x : X)
    {A : Subalgebra k K} (h : A ≤ M'.stalkSubalgebra x) (c : A) :
    stalkToField M' x (((stalkEquivStalkSubalgebra M' x).symm.toRingHom.comp (Subalgebra.inclusion h).toRingHom) c) =
      c :=
  congrArg Subtype.val ((stalkEquivStalkSubalgebra M' x).apply_symm_apply (Subalgebra.inclusion h c))

private theorem mem_normalization {R : Subalgebra k K} {y : K} (hy : _root_.IsIntegral R y) :
    y ∈ _root_.Desingularization.LogRegularModels.normalization R := by
  unfold _root_.Desingularization.LogRegularModels.normalization
  exact Algebra.subset_adjoin hy

private theorem aux_normalization_le {R L : Subalgebra k K} (h : ∀ y : K, _root_.IsIntegral R y → y ∈ L) :
    _root_.Desingularization.LogRegularModels.normalization R ≤ L := by
  unfold _root_.Desingularization.LogRegularModels.normalization
  exact Algebra.adjoin_le (fun y hy => h y hy)

private theorem mem_localizationAt {A : Subalgebra k K} {p : Ideal A} {y : K} (hy : y ∈ A) :
    y ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl hy)

private theorem aux_inv_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (c : A) (hc : c ∉ p) :
    (c : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)

private theorem localizationAt_le {A : Subalgebra k K} {p : Ideal A} {L : Subalgebra k K} (hA : A ≤ L)
    (hinv : ∀ c : A, c ∉ p → (c : K)⁻¹ ∈ L) : _root_.Desingularization.LogRegularModels.localizationAt A p ≤ L := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  refine Algebra.adjoin_le ?_
  rintro y (hy | ⟨c, hc, rfl⟩)
  · exact hA hy
  · exact hinv c hc

private theorem sectionsToField_normalizationModel_mem {U : S.Opens} (hU : IsAffineOpen U)
    {x' : Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S} (hxU : Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x' ∈ U)
    (b : Γ(Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S, Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ⁻¹ᵁ U)) :
    Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF)
        (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_normalization_mem_preimage (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hxU)) b ∈
      _root_.Desingularization.LogRegularModels.normalization (M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')) := by
  apply mem_normalization
  exact integral_mem_stalkSubalgebra_normalization M hxU _
    (isIntegral_sectionsToField_normalizationModel M hNF (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hxU) hU b)

theorem stalkSubalgebra_normalizationModel_mem_spec (x' : Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) : (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x' ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization (M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x'))) := by
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp (S.isBasis_affineOpens)
    (show Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x' ∈ (⊤ : S.Opens) from trivial)
  have hU' : IsAffineOpen U := hU
  have hx'W : x' ∈ Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ⁻¹ᵁ U := hxU
  have hAR' : _root_.Desingularization.LogRegularModels.normalization (M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')) ≤
      (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x' := by
    refine aux_normalization_le (fun y hy => ?_)
    obtain ⟨m, hmu, b, hb⟩ := exists_unit_mul_eq_sectionsToField M hNF hU' hxU y hy
    obtain ⟨-, hm0, hminv⟩ := isUnitIn_sectionsToField_of_isUnit_germ M hNF hxU m hmu
    have hbR := sectionsToField_mem_stalkSubalgebra M hNF hx'W b
    have hy' : y = (Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField M (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hxU) m)⁻¹ *
        Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF)
          (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_normalization_mem_preimage (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hxU)) b := by
      rw [← hb, inv_mul_cancel_left₀ hm0]
    rw [hy']
    exact mul_mem hminv hbR
  let e' := stalkEquivStalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) x'
  let g : _root_.Desingularization.LogRegularModels.normalization (M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')) →+*
      (Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).presheaf.stalk x' :=
    e'.symm.toRingHom.comp (Subalgebra.inclusion hAR').toRingHom
  have hg : ∀ c, IsUnit (g c) ↔ _root_.Desingularization.LogRegularModels.IsUnitIn ((Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x') (c : K) := by
    intro c
    have h := isUnit_stalkToField_iff (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) (g c)
    have h2 : stalkToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) x' (g c) = c :=
      stalkToField_comp_symm _ x' hAR' c
    rw [h2] at h
    exact h.symm
  have hp : ∀ c, c ∉ Ideal.comap g (IsLocalRing.maximalIdeal _) ↔
      _root_.Desingularization.LogRegularModels.IsUnitIn ((Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x') (c : K) := by
    intro c
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact hg c
  unfold _root_.Desingularization.LogRegularModels.spec
  rw [Set.mem_setOf_eq]
  refine ⟨Ideal.comap g (IsLocalRing.maximalIdeal _), inferInstance, le_antisymm ?_ ?_⟩
  · refine stalkSubalgebra_le _ _ _ (fun a => ?_)
    obtain ⟨b, t, ht, hbt⟩ := Desingularization.SemistableReduction.SchemeModels.Normalization.exists_mul_germ_eq_germ (hU'.preimage _) hx'W a
    have htu : _root_.Desingularization.LogRegularModels.IsUnitIn ((Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x')
        (Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF)
          (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_normalization_mem_preimage (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hxU)) t) := by
      have := (isUnit_stalkToField_iff (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) _).mpr ht
      rwa [stalkToField_germ] at this
    obtain ⟨-, ht0, -⟩ := id htu
    have hbA := sectionsToField_normalizationModel_mem M hNF hU' hxU b
    have htA := sectionsToField_normalizationModel_mem M hNF hU' hxU t
    have heq : stalkToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) x' a =
        Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF)
          (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_normalization_mem_preimage (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hxU)) b *
        (Desingularization.SemistableReduction.SchemeModels.Normalization.sectionsToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF)
          (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_normalization_mem_preimage (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_mem_of_mem hxU)) t)⁻¹ := by
      have h := congrArg (stalkToField (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) x') hbt
      rw [map_mul, stalkToField_germ, stalkToField_germ] at h
      rw [← h, mul_inv_cancel_right₀ ht0]
    rw [heq]
    exact mul_mem (mem_localizationAt hbA) (aux_inv_mem_localizationAt ⟨_, htA⟩ ((hp _).mpr htu))
  · refine localizationAt_le hAR' (fun c hc => ?_)
    obtain ⟨-, -, hinv⟩ := (hp c).mp hc
    exact hinv

end Desingularization.SemistableReduction.SchemeModels.Normalization
