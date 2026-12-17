import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.NormalizedBlowupCompositionClosed
import Desingularization.FunctorialResolution.BlowupTowerSchemes.IntegralClosureFiniteness
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.NormalizedBlowupComposition

variable {k : Type u} [Field k] {j : ℕ}

private theorem fse_dense_preimage_toBase {X : Scheme.{u}} (T : Desingularization.Functorial.BlowupTower X) :
    ∀ (i : ℕ) {S : Set X}, Dense S → Dense ((T.toBase i) ⁻¹' S) := by
  intro i
  induction i with
  | zero =>
    intro S hS
    have := T.isIso_toBase_zero
    exact hS.preimage (T.toBase 0).isOpenEmbedding.isOpenMap
  | succ i ih =>
    intro S hS
    have hb := T.isBlowup i
    have hd : Dense ((T.blowupMap i) ⁻¹' ((T.center i).support : Set (T.stage i))ᶜ) := by
      have h1 := Composition.dense_compl_support_of_isNowhereDense _
        (isNowhereDense_support_of_isEffectiveCartier hb.1)
      convert h1 using 1
      ext x
      simp
    have h2 := TowerAppend.dense_preimage_of_isBlowup hb hd (ih hS)
    rw [← T.blowupMap_comp_toBase i]
    exact h2

private theorem fse_isNowhereDense_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ S : Set Y, Dense S → Dense (f ⁻¹' S)) {Z : Set Y} (hZ : IsClosed Z) (hZn : IsNowhereDense Z) :
    IsNowhereDense (f ⁻¹' Z) := by
  have h1 := (isClosed_isNowhereDense_iff_compl.1 ⟨hZ, hZn⟩).2
  have hc : IsClosed (f ⁻¹' Z) := hZ.preimage f.continuous
  refine (isClosed_isNowhereDense_iff_compl.2 ⟨hc.isOpen_compl, ?_⟩).2
  simpa [Set.preimage_compl] using hf _ h1

private theorem fse_isNowhereDense_of_cover {X : Scheme.{u}} {ι : Type*} (U : ι → Scheme.{u}) (e : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (e i)] (hcov : ⋃ i, Set.range (e i) = Set.univ) (I : X.IdealSheafData)
    (h : ∀ i, IsNowhereDense ((I.comap (e i)).support : Set (U i))) : IsNowhereDense (I.support : Set X) := by
  rw [I.support.isClosed.isNowhereDense_iff]
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hxU : x ∈ ⋃ i, Set.range (e i) := hcov ▸ Set.mem_univ x
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hxU
  have h' := ((I.comap (e i)).support.isClosed.isNowhereDense_iff).1 (h i)
  have hy : y ∈ interior ((I.comap (e i)).support : Set (U i)) := by
    refine interior_maximal ?_ (isOpen_interior.preimage (e i).continuous) hx
    intro z hz
    exact Scheme.IdealSheafData.mem_support_comap.2 (interior_subset hz)
  rw [h'] at hy
  exact hy

private theorem fse_ofIdealTop_mono {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    Scheme.IdealSheafData.ofIdealTop I ≤ Scheme.IdealSheafData.ofIdealTop J := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.map_mono h

private theorem fse_isNowhereDense_spec_span {T : Type u} [CommRing T] (S : Set T) {a : T} (ha : a ∈ S)
    (hnzd : a ∈ nonZeroDivisors T) :
    IsNowhereDense ((specIdealSheafOfIdeal (Ideal.span S)).support : Set (Spec (CommRingCat.of T))) := by
  have hc := mem_nonZeroDivisors_of_isIso (Scheme.ΓSpecIso (CommRingCat.of T)).inv hnzd
  refine (isNowhereDense_support_of_isEffectiveCartier
    (isEffectiveCartier_span_nonZeroDivisor (Spec (CommRingCat.of T)) _ hc)).mono ?_
  intro x hx
  refine Scheme.IdealSheafData.support_antitone ?_ hx
  rw [specIdealSheafOfIdeal]
  apply fse_ofIdealTop_mono
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ha)

private theorem fse_locGen_of_charts (hEC : IsEffectiveCartierOfStalkwisePrincipal.{u})
    (hCSt : ChartStalkLocalization.{u}) {Y XX : Scheme.{u}} [IsAffine Y] [IsLocallyNoetherian XX]
    {ι : Type*} (T : ι → CommRingCat.{u}) (e : ∀ i, Spec (T i) ⟶ XX) [∀ i, IsOpenImmersion (e i)]
    (hcov : ⋃ i, Set.range (e i) = Set.univ) (F : XX ⟶ Y) (φ : ∀ i, Γ(Y, ⊤) ⟶ T i)
    (hF : ∀ i, e i ≫ F = Spec.map (φ i) ≫ Y.isoSpec.inv) (I : Ideal Γ(Y, ⊤))
    (hI : ∀ i, ∃ t ∈ nonZeroDivisors (T i), I.map (φ i).hom = Ideal.span {t}) :
    IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop I).comap F) := by
  apply isEffectiveCartier_comap_of_stalkwise_principal hEC
  intro z
  have hzU : z ∈ ⋃ i, Set.range (e i) := hcov ▸ Set.mem_univ z
  obtain ⟨i, Q, rfl⟩ := Set.mem_iUnion.1 hzU
  obtain ⟨ψ, hψ⟩ := exists_stalk_equiv_of_chart hCSt (e i) F (φ i) (hF i) Q
  obtain ⟨t, ht, hIt⟩ := hI i
  exact principal_of_chart (φ i) Q _ ψ hψ I ht hIt

private theorem fse_comap_pow_le {Y XX : Scheme.{u}} [IsAffine Y] {T : CommRingCat.{u}} (e : Spec T ⟶ XX)
    (F : XX ⟶ Y) (φ : Γ(Y, ⊤) ⟶ T) (h : e ≫ F = Spec.map φ ≫ Y.isoSpec.inv) (I : Ideal Γ(Y, ⊤)) (n : ℕ)
    (J : Ideal T) (hJ : (I ^ n).map φ.hom ≤ J) :
    (((Scheme.IdealSheafData.ofIdealTop I).comap F) ^ n).comap e ≤ specIdealSheafOfIdeal J := by
  rw [Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp, h, comap_spec_isoSpec,
    ← spec_ideal_pow, ← Ideal.map_pow]
  exact spec_ideal_mono hJ

private theorem fse_spec_incl {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (S T : Subalgebra A K)
    (h : S ≤ T) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h : S →+* T)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A S)) =
      Spec.map (CommRingCat.ofHom (algebraMap A T)) := by
  rw [← Spec.map_comp]
  congr 1

private theorem fse_regular_of_chart (hCSt : ChartStalkLocalization.{u}) {Y Z : Scheme.{u}} [IsAffine Y]
    {T : CommRingCat.{u}} (e : Spec T ⟶ Z) [IsOpenImmersion e] (F : Z ⟶ Y) (φ : Γ(Y, ⊤) ⟶ T)
    (h : e ≫ F = Spec.map φ ≫ Y.isoSpec.inv) (y : Y) (I : Ideal Γ(Y, ⊤))
    (hreg : ∀ (Q : Ideal T) [Q.IsPrime], Q.comap φ.hom ≤ ((isAffineOpen_top Y).primeIdealOf ⟨y, trivial⟩).asIdeal →
      IsRegularLocalRing (Localization.AtPrime Q) ∧ ∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        I.map ((algebraMap T (Localization.AtPrime Q)).comp φ.hom) = Ideal.span {t})
    (Q : Spec T) (hQ : F (e Q) ⤳ y) :
    IsRegularLocalRing (Z.presheaf.stalk (e Q)) ∧ ∃ t ∈ nonZeroDivisors (Z.presheaf.stalk (e Q)),
      I.map ((F.appTop ≫ Z.presheaf.germ ⊤ (e Q) trivial).hom) = Ideal.span {t} := by
  obtain ⟨ψ, hψ⟩ := exists_stalk_equiv_of_chart hCSt e F φ h Q
  have hFQ : F (e Q) = Y.isoSpec.inv (Spec.map φ Q) := by
    have h2 := congrArg (fun f : Spec T ⟶ Y => f Q) h
    simpa using h2
  have hsp : Y.isoSpec.inv (Spec.map φ Q) ⤳ y := hFQ ▸ hQ
  have hle := comap_le_of_specializes φ (toPrimeSpectrum Q) y hsp
  obtain ⟨hR, t, ht, hIt⟩ := hreg (toPrimeSpectrum Q).asIdeal hle
  refine ⟨?_, principal_of_localization φ _ _ ψ hψ I ht hIt⟩
  exact IsRegularLocalRing.of_ringEquiv ψ

private theorem fse_regular_of_subalgebra_chart (hCSt : ChartStalkLocalization.{u}) {Y Z : Scheme.{u}} [IsAffine Y]
    {K : Type u} [CommRing K] [Algebra Γ(Y, ⊤) K] (S : Subalgebra Γ(Y, ⊤) K)
    (e : Spec (CommRingCat.of S) ⟶ Z) [IsOpenImmersion e] (F : Z ⟶ Y)
    (h : e ≫ F = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, ⊤) S)) ≫ Y.isoSpec.inv) (y : Y)
    (P : Ideal Γ(Y, ⊤)) (hP : P = ((isAffineOpen_top Y).primeIdealOf ⟨y, trivial⟩).asIdeal) (I J : Ideal Γ(Y, ⊤))
    (hreg : ∀ (Q : Ideal S) [Q.IsPrime], Q.comap (algebraMap Γ(Y, ⊤) S) ≤ P →
      IsRegularLocalRing (Localization.AtPrime Q) ∧
      (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        J.map (algebraMap Γ(Y, ⊤) (Localization.AtPrime Q)) = Ideal.span {t}) ∧
      (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        I.map (algebraMap Γ(Y, ⊤) (Localization.AtPrime Q)) = Ideal.span {t}))
    (Q : Spec (CommRingCat.of S)) (hQ : F (e Q) ⤳ y) :
    IsRegularLocalRing (Z.presheaf.stalk (e Q)) ∧ ∃ t ∈ nonZeroDivisors (Z.presheaf.stalk (e Q)),
      I.map ((F.appTop ≫ Z.presheaf.germ ⊤ (e Q) trivial).hom) = Ideal.span {t} := by
  subst hP
  refine fse_regular_of_chart hCSt e F _ h y I (fun Q' _ hQ' => ?_) Q hQ
  obtain ⟨hR, -, t, ht, hIt⟩ := hreg Q' hQ'
  refine ⟨hR, t, ht, ?_⟩
  rw [← hIt, IsScalarTower.algebraMap_eq Γ(Y, ⊤) S (Localization.AtPrime Q')]
  rfl

set_option maxHeartbeats 1000000 in
theorem exists_first_stage (hCS : BlowupTowerChartsGlue.{u}) (hPos : BlowupTowerLengthsPositive.{u}) (hCC : BlowupTowerIdealsInvariant.{u})
    (hF : NormalizedBlowupFactorization.{u}) (hKK : ResidualIdealOfIntegralDependence.{u}) (hCSt : ChartStalkLocalization.{u}) (hCL : IdealSheafLeOfCover.{u})
    (hEC : IsEffectiveCartierOfStalkwisePrincipal.{u}) [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) (𝔞 : Ideal Γ(W.scheme, ⊤)) (m : ℕ)
    (cc : Fin m → Γ(W.scheme, ⊤)) (mn : Fin m → ℕ) (nnG : ∀ i, Fin (mn i) → FractionRing Γ(W.scheme, ⊤))
    (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → FractionRing Γ(W.scheme, ⊤))
    (hc : BlowupTowerData R W hW w 𝔞 m cc mn nnG mJ JG) :
    ∃ (Nj Z : Scheme.{u}) (ν : Nj ⟶ (R.T W).stage j) (σ : Z ⟶ Nj) (K2 KK₀ : Nj.IdealSheafData) (n' : ℕ)
      (c0 : Γ(W.scheme, ⊤)), FirstStage R W w 𝔞 Nj Z ν σ K2 KK₀ n' c0 := by
  classical
  have : IsAffine W.scheme := hW
  have := W.reduced
  have := W.locally_of_finite_type
  have : IsLocallyNoetherian W.scheme := LocallyOfFiniteType.isLocallyNoetherian W.structureMap
  have : IsNoetherian W.scheme := {}
  have hc0 := hc
  obtain ⟨hm, hmn, hmJ⟩ := hPos k p j R W hW w 𝔞 m cc mn nnG mJ JG hc
  obtain ⟨hgen, hcenter, h𝔞inv, hccnzd, hprinc, hnnG, hJG, h𝔟inv, h𝔟S, hnnS, ⟨N, h𝔟N, hclos⟩,
    ⟨e, he⟩, ⟨e', he'⟩, hglue1, hglue2, hreg, hfun⟩ := hc
  let alg : Algebra k Γ(W.scheme, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.structureMap.appLE ⊤ ⊤ le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(W.scheme, ⊤) := by
    have h1 := LocallyOfFiniteType.finiteType_appLE W.structureMap (isAffineOpen_top _) (isAffineOpen_top _) le_top
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom x, by simp⟩)
    exact RingHom.FiniteType.comp h1 h2
  obtain ⟨XX, π₁, η₁, e₁, hπ₁, he₁o, he₁c, -, -, he₁π, nn, hnn, X₂, π₂, η₂, e₂, hπ₂, he₂o, he₂c, -, -, he₂π,
    J', hJ', X₃, π₃, η₃, e₃, hπ₃, he₃o, he₃c, -, -, he₃π⟩ :=
    hCS k Γ(W.scheme, ⊤) m cc mn nnG mJ JG hm hmn hmJ hccnzd hnnG hJG hglue1 hglue2
  obtain ⟨Nj, ν, hνfin, hNnorm, ⟨U, hUd, hUiso, hUpre⟩, hμ⟩ := hcenter
  have hNnoeth : IsProper (ν ≫ (R.T W).toBase j) := isProper_of_isNormalizedBlowup hμ
  have : IsLocallyNoetherian Nj := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ (R.T W).toBase j)
  have : CompactSpace Nj := QuasiCompact.compactSpace_of_compactSpace (ν ≫ (R.T W).toBase j)
  have : IsNoetherian Nj := {}
  have : ∀ x : Nj, _root_.IsReduced (Nj.presheaf.stalk x) := fun x => by
    have := (hNnorm x).1
    infer_instance
  have : IsReduced Nj := isReduced_of_isReduced_stalk Nj
  have hπ₁' : IsNormalizedBlowup (π₁ ≫ W.scheme.isoSpec.inv)
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range cc))) := by
    have h1 := isNormalizedBlowup_comp_iso hπ₁ W.scheme.isoSpec.symm
    simp only [Iso.symm_hom, Iso.symm_inv] at h1
    rwa [spec_ideal_comap_isoSpec] at h1
  have : IsProper (π₁ ≫ W.scheme.isoSpec.inv) := isProper_of_isNormalizedBlowup hπ₁'
  have : IsLocallyNoetherian XX := LocallyOfFiniteType.isLocallyNoetherian (π₁ ≫ W.scheme.isoSpec.inv)
  have hm0 : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i0⟩ := hm0
  have h𝔟nd : IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range cc))).support : Set W.scheme) := by
    refine (isNowhereDense_support_of_isEffectiveCartier
      (isEffectiveCartier_span_nonZeroDivisor W.scheme (cc i0) (hccnzd i0))).mono ?_
    intro x hx
    exact support_ofIdeal_top_antitone (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self i0))) hx
  let ιA : Γ(W.scheme, ⊤) →ₐ[Γ(W.scheme, ⊤)] FractionRing Γ(W.scheme, ⊤) := Algebra.ofId _ _
  let Xs : Fin m → Subalgebra Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) := fun i =>
    normalizedBlowupSubalgebra (Set.range ιA) (Set.range (ιA ∘ cc)) (ιA (cc i))
  have hπ₁𝔞 : IsLocallyGeneratedByNonZeroDivisor
      ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (π₁ ≫ W.scheme.isoSpec.inv)) := by
    have := he₁o
    refine fse_locGen_of_charts hEC hCSt (fun i => CommRingCat.of (Xs i)) e₁ he₁c _
      (fun i => CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) (Xs i))) (fun i => ?_) 𝔞 (fun i => ?_)
    · rw [← Category.assoc, he₁π i]
    · obtain ⟨t, htX, htnzd, hspan⟩ := hprinc i
      have hmap := ideal_map_eq_of_span (Xs i) 𝔞 {t} (Set.singleton_subset_iff.2 htX) hspan
      refine ⟨⟨t, htX⟩, BlowupTowerSchemes.mem_nonZeroDivisors_subalgebra _ htnzd, hmap.trans ?_⟩
      congr 1
      ext x
      simp [Subtype.ext_iff]
  obtain ⟨ρ, hρμ, hρ⟩ := hF W.scheme Nj XX (ν ≫ (R.T W).toBase j) (π₁ ≫ W.scheme.isoSpec.inv)
    (Scheme.IdealSheafData.ofIdealTop 𝔞) (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range cc)))
    hμ hπ₁' h𝔟nd hπ₁𝔞
  have hμloc := Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hμ
  obtain ⟨KK, -, hKKeq, hKKsupp⟩ := hKK Nj W.scheme (ν ≫ (R.T W).toBase j) 𝔞 (Ideal.span (Set.range cc)) N
    inferInstance hNnorm hμloc (fun x hx => mem_integralClosure_of_mem (h𝔟N hx))
  have hμdense : ∀ S : Set W.scheme, Dense S → Dense ((ν ≫ (R.T W).toBase j) ⁻¹' S) := fun S hS => by
    have h1 := fse_dense_preimage_toBase (R.T W) j hS
    have := hUiso
    exact Composition.dense_preimage_of_isIso_restrict ν U hUpre h1
  have h𝔟Nnd : IsNowhereDense (((Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range cc))).comap
      (ν ≫ (R.T W).toBase j)).support : Set Nj) := by
    have hset : (((Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range cc))).comap
        (ν ≫ (R.T W).toBase j)).support : Set Nj) = (ν ≫ (R.T W).toBase j) ⁻¹'
          ((Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range cc))).support : Set W.scheme) := by
      ext x
      exact Scheme.IdealSheafData.mem_support_comap
    rw [hset]
    exact fse_isNowhereDense_preimage _ hμdense (Scheme.IdealSheafData.support _).isClosed h𝔟nd
  have hid : IsNormalization (𝟙 Nj) := by
    refine ⟨inferInstance, hNnorm, ⊤, ?_, inferInstance, ?_⟩
    · simp
    · simp
  have he₂c' : ⋃ p : (Σ i, Fin (mn i)), Set.range (e₂ p.1 p.2) = Set.univ := by
    rw [Set.iUnion_sigma]
    exact he₂c
  let Xs2 : ∀ i, Fin (mn i) → Subalgebra Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) := fun i l =>
    normalizedBlowupSubalgebra (Xs i) (Set.range (nnG i)) (nnG i l)
  have hch2 : ∀ i l, e₂ i l ≫ π₂ ≫ π₁ ≫ W.scheme.isoSpec.inv =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) (Xs2 i l))) ≫ W.scheme.isoSpec.inv := by
    intro i l
    rw [← Category.assoc, he₂π i l, Category.assoc, ← Category.assoc (e₁ i), he₁π i, ← Category.assoc,
      fse_spec_incl]
  have hnnle : ((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap (ν ≫ (R.T W).toBase j)).comap ρ ^ e ≤ nn := by
    refine hCL XX (Fin m) (fun i => CommRingCat.of (Xs i)) e₁ he₁o he₁c _ _ (fun i => ?_)
    rw [← Scheme.IdealSheafData.comap_comp, hρμ, hnn i]
    refine fse_comap_pow_le (e₁ i) _ (CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) (Xs i)))
      (by rw [← Category.assoc, he₁π i]) _ e _ ?_
    exact ideal_map_le_of_span (Xs i) _ _ (fun x ⟨l, hl⟩ => hl ▸ (hnnG i l).1) (he i)
  have hJ'le : ((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap (ν ≫ (R.T W).toBase j)).comap (π₂ ≫ ρ) ^ e' ≤ J' := by
    refine hCL X₂ (Σ i, Fin (mn i)) (fun p => CommRingCat.of (Xs2 p.1 p.2)) (fun p => e₂ p.1 p.2)
      (fun p => he₂o p.1 p.2) he₂c' _ _ (fun p => ?_)
    rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, hρμ, hJ' p.1 p.2]
    refine fse_comap_pow_le (e₂ p.1 p.2) _ (CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) (Xs2 p.1 p.2)))
      (hch2 p.1 p.2) _ e' _ ?_
    exact ideal_map_le_of_span (Xs2 p.1 p.2) _ _ (fun x ⟨l, hl⟩ => hl ▸ (hJG p.1 p.2 l).1) (he' p.1 p.2)
  have hnnnd : IsNowhereDense (nn.support : Set XX) := by
    have := he₁o
    refine fse_isNowhereDense_of_cover _ e₁ he₁c nn (fun i => ?_)
    rw [hnn i]
    exact fse_isNowhereDense_spec_span _ (a := ⟨nnG i ⟨0, hmn i⟩, (hnnG i _).1⟩) ⟨_, rfl⟩
      (BlowupTowerSchemes.mem_nonZeroDivisors_subalgebra _ (hnnG i _).2)
  have hJ'nd : IsNowhereDense (J'.support : Set X₂) := by
    have : ∀ p : (Σ i, Fin (mn i)), IsOpenImmersion (e₂ p.1 p.2) := fun p => he₂o p.1 p.2
    refine fse_isNowhereDense_of_cover _ (fun p : (Σ i, Fin (mn i)) => e₂ p.1 p.2) he₂c' J' (fun p => ?_)
    rw [hJ' p.1 p.2]
    exact fse_isNowhereDense_spec_span _ (a := ⟨JG p.1 p.2 ⟨0, hmJ p.1 p.2⟩, (hJG p.1 p.2 _).1⟩) ⟨_, rfl⟩
      (BlowupTowerSchemes.mem_nonZeroDivisors_subalgebra _ (hJG p.1 p.2 _).2)
  have hKKS : (KK.support : Set Nj) ⊆ ((((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap
      (ν ≫ (R.T W).toBase j)).comap (𝟙 Nj)).support : Set Nj) := by
    intro y hy
    rw [Scheme.IdealSheafData.comap_id]
    have h1 := hKKsupp y hy
    refine Scheme.IdealSheafData.mem_support_comap.2 ?_
    rw [Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf _ (isAffineOpen_top _) trivial,
      Scheme.IdealSheafData.ofIdealTop_ideal_top]
    by_contra hns
    exact h1 (hclos _ hns)
  obtain ⟨ρ₁, hρ₁, -, d₀, hd⟩ := normalizedBlowupCompClosed Nj Nj XX X₂ X₃ (𝟙 Nj)
    ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.T W).toBase j))
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range cc))).comap (ν ≫ (R.T W).toBase j))
    ((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap (ν ≫ (R.T W).toBase j))
    KK N ρ nn e π₂ J' e' π₃ hid ⟨XX, ρ, by rw [Scheme.IdealSheafData.comap_id]; exact hρ⟩
    (by rw [Scheme.IdealSheafData.comap_id]; exact hμloc)
    (Scheme.IdealSheafData.comap_mono _ (fse_ofIdealTop_mono h𝔟S)) h𝔟Nnd
    (by rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id, hKKeq, ofIdeal_top_pow,
      Scheme.IdealSheafData.comap_pow])
    hKKS hρ hnnle hnnnd hπ₂ hJ'le hJ'nd hπ₃
  obtain ⟨d₁, hd₁⟩ := hd d₀ le_rfl
  obtain ⟨hσ, KK₀, hK2, hKK₀⟩ := hd₁ d₁ le_rfl
  have hρ₁ρ : ρ₁ = ρ := by simpa using hρ₁
  subst hρ₁ρ
  rw [Scheme.IdealSheafData.comap_id] at hσ hK2 hKK₀
  rw [Scheme.IdealSheafData.comap_id] at hK2
  let Xs3 : ∀ i l, Fin (mJ i l) → Subalgebra Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) := fun i l l' =>
    normalizedBlowupSubalgebra (Xs2 i l) (Set.range (JG i l)) (JG i l l')
  refine ⟨Nj, X₃, ν, π₃ ≫ π₂ ≫ ρ₁, _, KK₀, N * d₀ * d₁, cc i0,
    ⟨hνfin, hNnorm, U, hUd, hUiso, hUpre⟩, hμ, hσ, hK2, hKK₀, hccnzd i0, ?_, h𝔟S (Ideal.subset_span ⟨i0, rfl⟩), ?_, ?_⟩
  · intro hpos
    have hN : N ≠ 0 := by
      rintro rfl
      simp at hpos
    exact Ideal.pow_le_self hN (h𝔟N (Ideal.subset_span ⟨i0, rfl⟩))
  · intro z hz
    have hzU : z ∈ ⋃ i, ⋃ l, ⋃ l', Set.range (e₃ i l l') := he₃c ▸ Set.mem_univ z
    simp only [Set.mem_iUnion] at hzU
    obtain ⟨i, l, l', Q, rfl⟩ := hzU
    have := he₃o i l l'
    have hch3 : e₃ i l l' ≫ (π₃ ≫ π₂ ≫ ρ₁) ≫ ν ≫ (R.T W).toBase j =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) (Xs3 i l l'))) ≫ W.scheme.isoSpec.inv := by
      rw [Category.assoc, Category.assoc, hρμ, ← Category.assoc, he₃π i l l', Category.assoc, hch2 i l,
        ← Category.assoc, fse_spec_incl]
    exact fse_regular_of_subalgebra_chart hCSt (Xs3 i l l') (e₃ i l l') _ hch3 w
      (primeOfPoint W hW w).asIdeal rfl (singularLocusIdeal R W) 𝔞 (hreg i l l') Q hz
  · intro s
    refine hCC k p j R W hW w 𝔞 m cc mn nnG mJ JG hc0 XX X₂ π₁ e₁ nn π₂ e₂ J' hπ₁ he₁o he₁c he₁π hnn hπ₂
      he₂o he₂c he₂π hJ' Nj ν hνfin hNnorm hμ ρ₁ ?_ d₀ d₁ s
    rw [← Category.assoc ν, ← Category.assoc, hρμ, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Desingularization.FunctorialResolution.LocalBlowupTower
