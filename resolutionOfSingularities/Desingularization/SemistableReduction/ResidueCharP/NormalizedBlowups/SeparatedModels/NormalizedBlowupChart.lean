import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.NormalizationPowSpan
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.NormalizedBlowupChartAdjoin
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.AffineSectionsSpan
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.PullbackIdealSheaf
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.BlowupStalkSpace
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.ModelOfSeparatedScheme
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.NormalizationIntegrallyClosed
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.UniqueDominatingPoint
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.StalkSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IdealSheafOfCoherentIdeal
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.IntegralClosureConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwayIntegrality
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart.PrincipalCenter
open Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.BlowupModels
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem stalkSubalgebra_genericPoint_eq_top {S : Scheme.{u}} [IsIntegral S] (N : SeparatedModel S vk K) : N.stalkSubalgebra (genericPoint S) = ⊤ :=
  eq_top_iff.2 fun r _ => SectionsImage.mem_stalkSubalgebra_genericPoint N r

theorem eq_top_of_nonunitsIn_subset {R : Subalgebra vk.integer K} (hF : IsFractionSubalgebra R) (h : nonunitsIn R ⊆ nonunitsIn (⊤ : Subalgebra vk.integer K)) : R = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF z
  have hu : IsUnitIn R b := by
    by_contra hn
    obtain ⟨-, hn'⟩ := h ⟨hb, hn⟩
    exact hn' ⟨trivial, hb0, trivial⟩
  rw [div_eq_mul_inv]
  exact R.mul_mem ha hu.2.2

theorem apply_genericPoint_eq {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] (M : SeparatedModel Z vk K) (Mn : SeparatedModel Zn vk K) (ν : Zn ⟶ Z)
    (hC : IsCompatible M Mn ν) : ν (genericPoint Zn) = genericPoint Z := by
  have hd := SectionsImage.dominates_of_isCompatible M Mn ν hC (genericPoint Zn)
  rw [stalkSubalgebra_genericPoint_eq_top Mn] at hd
  have h1 : M.stalkSubalgebra (ν (genericPoint Zn)) = ⊤ := eq_top_of_nonunitsIn_subset (Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.isFractionSubalgebra_stalkSubalgebra M.toValuedFunctionFieldModel _) hd.2
  exact PullbackIdeal.stalkSubalgebra_injective M (localRingMemSpecSelf k) (dominatingPointUnique k) (h1.trans (stalkSubalgebra_genericPoint_eq_top M).symm)

variable {O' : Type u} [CommRing O']

noncomputable def constantsToSections {Z : Scheme.{u}} (pz : Z ⟶ Spec (CommRingCat.of O')) (U : Z.Opens) : O' →+* Γ(Z, U) :=
  (pz.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom

theorem sectionsToField_constantsToSections {Z : Scheme.{u}} [IsIntegral Z] (M : SeparatedModel Z vk K) (pz : Z ⟶ Spec (CommRingCat.of O')) (U : Z.Opens)
    (hη : genericPoint Z ∈ U) (y : O') : SectionsImage.sectionsToField M U hη (constantsToSections pz U y) = M.baseFunction pz y := by
  simp only [constantsToSections, SectionsImage.sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE, ValuedFunctionFieldModel.baseFunction]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem baseFunction_mem_sectionsImage {Z : Scheme.{u}} [IsIntegral Z] (M : SeparatedModel Z vk K) (pz : Z ⟶ Spec (CommRingCat.of O')) (U : Z.Opens)
    (hη : genericPoint Z ∈ U) (y : O') : M.baseFunction pz y ∈ SectionsImage.sectionsImage M U hη := ⟨constantsToSections pz U y, sectionsToField_constantsToSections M pz U hη y⟩

theorem isUnitIn_baseFunction_iff {Z : Scheme.{u}} [IsIntegral Z] (M : SeparatedModel Z vk K) (pz : Z ⟶ Spec (CommRingCat.of O')) (x : Z) (y : O') :
    IsUnitIn (M.stalkSubalgebra x) (M.baseFunction pz y) ↔ y ∉ (pz x).asIdeal := by
  have e : M.baseFunction pz y = SectionsImage.stalkToField M x ((Z.presheaf.germ ⊤ x (show x ∈ (⊤ : Z.Opens) from trivial)).hom
      (pz.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y))) := by
    rw [SectionsImage.stalkToField_germ M x ⊤ (show x ∈ (⊤ : Z.Opens) from trivial)]; rfl
  rw [e, SectionsImage.isUnitIn_stalkToField_iff, ← Scheme.mem_basicOpen_top, ← Scheme.preimage_basicOpen_top]
  show pz x ∈ (Spec (CommRingCat.of O')).basicOpen _ ↔ _
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen _ _

theorem not_mem_asIdeal_iff_ne_closedPoint [IsDomain O'] [IsDiscreteValuationRing O'] {ϖ' : O'} (hϖ : Irreducible ϖ')
    (p : PrimeSpectrum O') : ϖ' ∉ p.asIdeal ↔ p ≠ IsLocalRing.closedPoint O' := by
  constructor
  · rintro h rfl
    exact h ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
  · intro hp hmem
    have hne : p.asIdeal ≠ ⊥ := fun h => hϖ.ne_zero (by rw [h] at hmem; exact hmem)
    have hmax : p.asIdeal.IsMaximal := Ideal.IsPrime.isMaximal p.isPrime hne
    exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax))

theorem isUnitIn_baseFunction_uniformizer_iff_ne_closedPoint [IsDomain O'] [IsDiscreteValuationRing O'] {Z : Scheme.{u}} [IsIntegral Z] (M : SeparatedModel Z vk K)
    (pz : Z ⟶ Spec (CommRingCat.of O')) {ϖ' : O'} (hϖ : Irreducible ϖ') (x : Z) :
    IsUnitIn (M.stalkSubalgebra x) (M.baseFunction pz ϖ') ↔ pz x ≠ IsLocalRing.closedPoint O' :=
  (isUnitIn_baseFunction_iff M pz x ϖ').trans (not_mem_asIdeal_iff_ne_closedPoint hϖ _)

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_sectionsImage_of_forall_mem_stalkSubalgebra {S : Scheme.{u}} [IsIntegral S] (N : SeparatedModel S vk K) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) {z : K} (h : ∀ x ∈ U, z ∈ N.stalkSubalgebra x) : z ∈ SectionsImage.sectionsImage N U hη := by
  have h1 := SectionsImage.mem_span_sectionsImage_of_forall N hU hη (T := {1}) (r := z) (fun x hx =>
    Submodule.mem_span_singleton.2 ⟨⟨z, h x hx⟩, by simp [Subalgebra.smul_def]⟩)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  rw [← ha]
  show (a : K) * 1 ∈ _
  rw [mul_one]; exact a.2

theorem mem_stalkSubalgebra_of_isIntegral {S : Scheme.{u}} [IsIntegral S] (N : SeparatedModel S vk K) (hnc : ∀ x, IsIntegrallyClosed (N.stalkSubalgebra x)) (x : S)
    {z : K} (hz : IsIntegral (N.stalkSubalgebra x) z) : z ∈ N.stalkSubalgebra x :=
  Desingularization.SemistableReduction.TerminalPresentations.Basics.Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.isFractionSubalgebra_stalkSubalgebra N.toValuedFunctionFieldModel x) (hnc x) z hz

theorem isNormal_sectionsImage {S : Scheme.{u}} [IsIntegral S] (N : SeparatedModel S vk K) (hnc : ∀ x, IsIntegrallyClosed (N.stalkSubalgebra x)) {U : S.Opens}
    (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) : IsNormal (SectionsImage.sectionsImage N U hη) := fun _ hz =>
  mem_sectionsImage_of_forall_mem_stalkSubalgebra N hU hη fun x hx => mem_stalkSubalgebra_of_isIntegral N hnc x (SectionsImage.isIntegral_mono (SectionsImage.sectionsImage_le_stalkSubalgebra N hx) hz)

theorem isNoetherianRing_sectionsImage {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] (N : SeparatedModel S vk K) (U : S.affineOpens)
    (hη : genericPoint S ∈ (U : S.Opens)) : IsNoetherianRing (SectionsImage.sectionsImage N U hη) := by
  haveI : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian U
  exact isNoetherianRing_of_ringEquiv Γ(S, U) (SectionsImage.sectionsEquivImage N U hη)

theorem exists_finite_generators_idealOfIdealSheaf {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] (N : SeparatedModel S vk K) (I : S.IdealSheafData)
    (U : S.affineOpens) (hη : genericPoint S ∈ (U : S.Opens)) :
    ∃ c : Set K, c.Finite ∧ c ⊆ SectionsImage.sectionsImage N U hη ∧
      span (SectionsImage.sectionsImage N U hη) (SectionsImage.sectionsToField N (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens)))) = span (SectionsImage.sectionsImage N U hη) c ∧
      ∀ x ∈ (U : S.Opens), N.idealOfIdealSheaf I (N.stalkSubalgebra x) = span (N.stalkSubalgebra x) c := by
  have := isNoetherianRing_sectionsImage N U hη
  have hS0 : SectionsImage.sectionsToField N (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens))) ⊆ SectionsImage.sectionsImage N U hη := by
    rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  obtain ⟨T, hTS, hTf, hTe⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_finite_subset_span_eq_of_isNoetherianRing inferInstance hS0
  refine ⟨T, hTf, hTS.trans hS0, hTe.symm, fun x hx => ?_⟩
  have hle : SectionsImage.sectionsImage N U hη ≤ N.stalkSubalgebra x := SectionsImage.sectionsImage_le_stalkSubalgebra N hx
  rw [idealEqSpanAffineSections k S N I U hη x hx, ← Desingularization.SemistableReduction.TerminalPresentations.Basics.Domination.span_span_of_le hle, ← hTe, Desingularization.SemistableReduction.TerminalPresentations.Basics.Domination.span_span_of_le hle]

variable {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] (M : SeparatedModel Z vk K) (Mn : SeparatedModel Zn vk K) (ν : Zn ⟶ Z)

theorem genericPoint_mem_preimage (hC : IsCompatible M Mn ν) {U : Z.Opens} (hη : genericPoint Z ∈ U) : genericPoint Zn ∈ ν ⁻¹ᵁ U := by
  show ν (genericPoint Zn) ∈ U
  rw [apply_genericPoint_eq M Mn ν hC]; exact hη

theorem sectionsToField_app_eq (hC : IsCompatible M Mn ν) {U : Z.Opens} (hη : genericPoint Z ∈ U) (hη' : genericPoint Zn ∈ ν ⁻¹ᵁ U) (g : Γ(Z, U)) :
    SectionsImage.sectionsToField Mn (ν ⁻¹ᵁ U) hη' ((ν.app U).hom g) = SectionsImage.sectionsToField M U hη g := by
  rw [← SectionsImage.stalkToField_germ Mn (genericPoint Zn) (ν ⁻¹ᵁ U) hη']
  have e := Scheme.Hom.germ_stalkMap_apply ν U (genericPoint Zn) hη' g
  erw [← e, SectionsImage.stalkToField_stalkMap M Mn ν hC, SectionsImage.stalkToField_germ]

theorem mem_normalization_sectionsImage [IsFinite ν] (hC : IsCompatible M Mn ν) {U : Z.Opens} (hU : IsAffineOpen U) (hη : genericPoint Z ∈ U)
    (hη' : genericPoint Zn ∈ ν ⁻¹ᵁ U) {z : K} (hz : z ∈ SectionsImage.sectionsImage Mn (ν ⁻¹ᵁ U) hη') : z ∈ normalization (SectionsImage.sectionsImage M U hη) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨p, hpm, hp⟩ := (ν.finite_app U hU).to_isIntegral b
  letI := (SectionsImage.sectionsToField M U hη).toAlgebra
  have hi : IsIntegral Γ(Z, U) (SectionsImage.sectionsToField Mn (ν ⁻¹ᵁ U) hη' b) := by
    refine ⟨p, hpm, ?_⟩
    have e : (SectionsImage.sectionsToField Mn (ν ⁻¹ᵁ U) hη').comp (ν.app U).hom = algebraMap Γ(Z, U) K :=
      RingHom.ext fun g => sectionsToField_app_eq M Mn ν hC hη hη' g
    rw [← e, ← Polynomial.hom_eval₂, hp, map_zero]
  letI : Algebra Γ(Z, U) (SectionsImage.sectionsImage M U hη) :=
    ((SectionsImage.sectionsToField M U hη).codRestrict (SectionsImage.sectionsImage M U hη).toSubring
      fun a => show SectionsImage.sectionsToField M U hη a ∈ (SectionsImage.sectionsImage M U hη).toSubring from ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower Γ(Z, U) (SectionsImage.sectionsImage M U hη) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 hi.tower_top

theorem normalization_sectionsImage_eq [IsFinite ν] (hC : IsCompatible M Mn ν) (hnc : ∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) {U : Z.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint Z ∈ U) (hη' : genericPoint Zn ∈ ν ⁻¹ᵁ U) :
    normalization (SectionsImage.sectionsImage M U hη) = SectionsImage.sectionsImage Mn (ν ⁻¹ᵁ U) hη' := by
  refine le_antisymm (fun z hz => mem_sectionsImage_of_forall_mem_stalkSubalgebra Mn (hU.preimage ν) hη' fun x' hx' => ?_)
    (fun _ hz => mem_normalization_sectionsImage M Mn ν hC hU hη hη' hz)
  have hle : SectionsImage.sectionsImage M U hη ≤ Mn.stalkSubalgebra x' :=
    (SectionsImage.sectionsImage_le_stalkSubalgebra M (show ν x' ∈ U from hx')).trans (SectionsImage.dominates_of_isCompatible M Mn ν hC x').1
  exact Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.NormalizationMonotonicity.normalization_le hle (fun w hw => mem_stalkSubalgebra_of_isIntegral Mn hnc x' hw) hz

variable {O' : Type u} [CommRing O']

theorem sectionsImage_fg_of_locallyOfFiniteType (κ : O' ≃+* vk.integer) (pz : Z ⟶ Spec (CommRingCat.of O')) [LocallyOfFiniteType pz]
    (hfn : ∀ y : O', M.baseFunction pz y = algebraMap k K (κ y : k)) {U : Z.Opens} (hU : IsAffineOpen U) (hne : genericPoint Z ∈ U) :
    (SectionsImage.sectionsImage M U hne).FG := by
  obtain ⟨A', hA', hfg, -⟩ := Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.exists_fg_isFractionSubalgebra_sections M.toValuedFunctionFieldModel κ pz hfn hne hU
  have e : A' = SectionsImage.sectionsImage M U hne := by
    ext y
    rw [hA' y]
    exact Iff.rfl
  exact e ▸ hfg

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def principalIdeal (g : K) : IdealSheaf vk K := fun R => span R {g}

noncomputable def principalPowMulIntegralClosurePow (g : K) (J : IdealSheaf vk K) (s d : ℕ) : IdealSheaf vk K := idealMul (idealPow (principalIdeal g) s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow J d))

theorem span_pow_subset {A : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ A) (n : ℕ) :
    ((Submodule.span A S ^ n : Submodule A K) : Set K) ⊆ A := by
  have h1 : Submodule.span A S ≤ 1 :=
    Submodule.span_le.2 fun z hz => Submodule.mem_one.2 ⟨⟨z, hS hz⟩, rfl⟩
  have hle : ∀ n : ℕ, Submodule.span A S ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h1).trans (by rw [one_mul])
  intro z hz
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (hle n hz)
  exact y.2

theorem integralClosureSpanPow_subset (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) {A : Subalgebra vk.integer K} (hN : IsNormal A) {S : Set K} (hS : S ⊆ A) (d : ℕ) :
    integralClosureSpanPow A S d ⊆ A := fun z hz => hN z (hK.base.normal_val.2 fun O hO hAO =>
  Desingularization.SemistableReduction.TerminalPresentations.Basics.Domination.span_subset_of_subset (fun x hx => hAO (span_pow_subset hS d hx)) (hK.iclVal.1 hz O hO hAO))

theorem spanPowMulIntegralClosureSpanPow_subset (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) {A : Subalgebra vk.integer K} (hN : IsNormal A) {S c : Set K} (hS : S ⊆ A) (hc : c ⊆ A) (s d : ℕ) :
    spanPowMulIntegralClosureSpanPow A A c S s d ⊆ A := by
  rintro _ ⟨x, hx, h, hh, rfl⟩
  exact A.mul_mem (span_pow_subset hc s hx) (integralClosureSpanPow_subset hK hN hS d hh)

theorem pow_mul_pow_mem_spanPowMulIntegralClosureSpanPow (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) {O A : Subalgebra vk.integer K} {S : Set K} {g : K} {n : ℕ}
    (hgn : g ^ n ∈ Submodule.span A S) (s d : ℕ) : g ^ s * (g ^ n) ^ d ∈ spanPowMulIntegralClosureSpanPow O A {g} S s d := by
  refine ⟨g ^ s, ?_, (g ^ n) ^ d, ?_, rfl⟩
  · show g ^ s ∈ (Submodule.span O {g} ^ s : Submodule O K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_singleton g)) s
  · have h : (g ^ n) ^ d ∈ (Submodule.span A S ^ d : Submodule A K) := Submodule.pow_mem_pow _ hgn d
    exact hK.iclSpan.2.2.1 (Submodule.subset_span h)

theorem isLocallyFinitelyGenerated_principalPowMulIntegralClosurePow (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] (N : SeparatedModel S vk K)
    (hnc : ∀ x, IsIntegrallyClosed (N.stalkSubalgebra x)) (I : S.IdealSheafData) {g : K} (hg0 : g ≠ 0)
    (hgA : ∀ (U : S.Opens) (hη : genericPoint S ∈ U), g ∈ SectionsImage.sectionsImage N U hη) {n : ℕ} (hgn : ∀ x, g ^ n ∈ N.idealOfIdealSheaf I (N.stalkSubalgebra x))
    (s d : ℕ) : SectionsImage.IsLocallyFinitelyGenerated N (principalPowMulIntegralClosurePow g (N.idealOfIdealSheaf I) s d) := by
  intro U hU hη
  set A := SectionsImage.sectionsImage N U hη
  obtain ⟨S', -, hSA, -, hgen⟩ := exists_finite_generators_idealOfIdealSheaf N I ⟨U, hU⟩ hη
  have hN := isNormal_sectionsImage N hnc hU hη
  have hcA : ({g} : Set K) ⊆ A := Set.singleton_subset_iff.2 (hgA U hη)
  have hE : ∀ x ∈ U, principalPowMulIntegralClosurePow g (N.idealOfIdealSheaf I) s d (N.stalkSubalgebra x) = span (N.stalkSubalgebra x) (spanPowMulIntegralClosureSpanPow A A {g} S' s d) := fun x hx =>
    localSpanPowMulIntegralClosurePow_of_integralClosureProperties hK A A (N.stalkSubalgebra x) {g} S' s d (principalIdeal g) (N.idealOfIdealSheaf I) le_rfl (SectionsImage.stalkSubalgebra_mem_spec N hU hx) hcA hSA rfl
      (hgen x hx)
  have := isNoetherianRing_sectionsImage N ⟨U, hU⟩ hη
  obtain ⟨T, hTS, hTf, hTe⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_finite_subset_span_eq_of_isNoetherianRing inferInstance (spanPowMulIntegralClosureSpanPow_subset hK hN hSA hcA s d)
  have hgS : g ^ n ∈ Submodule.span A S' :=
    SectionsImage.mem_span_sectionsImage_of_forall N hU hη fun x hx => by rw [← hgen x hx]; exact hgn x
  refine ⟨T, hTf, hTS.trans (spanPowMulIntegralClosureSpanPow_subset hK hN hSA hcA s d), ?_, fun x hx => ?_⟩
  · by_contra hne
    have h0 : ∀ f ∈ T, f = 0 := fun f hf => by_contra fun h => hne ⟨f, hf, h⟩
    have hmem : g ^ s * (g ^ n) ^ d ∈ span A T := by
      rw [hTe]; exact Submodule.subset_span (pow_mul_pow_mem_spanPowMulIntegralClosureSpanPow hK hgS s d)
    have hbot : Submodule.span A T = ⊥ := (Submodule.span_eq_bot).2 h0
    have : g ^ s * (g ^ n) ^ d = 0 := by
      have h' : g ^ s * (g ^ n) ^ d ∈ Submodule.span A T := hmem
      rw [hbot] at h'; exact h'
    exact mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ (pow_ne_zero _ hg0)) this
  · have hle : A ≤ N.stalkSubalgebra x := SectionsImage.sectionsImage_le_stalkSubalgebra N hx
    rw [hE x hx, ← Desingularization.SemistableReduction.TerminalPresentations.Basics.Domination.span_span_of_le hle, ← hTe, Desingularization.SemistableReduction.TerminalPresentations.Basics.Domination.span_span_of_le hle]

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] (M : SeparatedModel Z vk K) (Mn : SeparatedModel Zn vk K) (ν : Zn ⟶ Z)

theorem idealOfIdealSheaf_map_eq_span_of_preimage [IsFinite ν] (hC : IsCompatible M Mn ν) (Jb : IdealSheaf vk K) (hJb : SectionsImage.IsLocallyFinitelyGenerated Mn Jb) {U : Z.Opens}
    (hU : IsAffineOpen U) (hη : genericPoint Z ∈ U) (E : Set K) (hESubSectionsImage : E ⊆ SectionsImage.sectionsImage M U hη)
    (hEn : ∀ h ∈ normalization (SectionsImage.sectionsImage M U hη), ∀ e ∈ E, h * e ∈ E)
    (hJE : ∀ x' : Zn, ν x' ∈ U → Jb (Mn.stalkSubalgebra x') = span (Mn.stalkSubalgebra x') E) :
    ∀ x ∈ U, M.idealOfIdealSheaf ((SectionsImage.idealSheaf Mn hJb).map ν) (M.stalkSubalgebra x) = span (M.stalkSubalgebra x) E := by
  intro x hx
  have hW : IsAffineOpen (ν ⁻¹ᵁ U) := hU.preimage _
  have hη' := genericPoint_mem_preimage M Mn ν hC hη
  have key : ∀ g : Γ(Z, U), g ∈ ((SectionsImage.idealSheaf Mn hJb).map ν).ideal ⟨U, hU⟩ ↔
      ∀ x' (_ : x' ∈ ν ⁻¹ᵁ U), SectionsImage.sectionsToField M U hη g ∈ Jb (Mn.stalkSubalgebra x') := by
    intro g
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, Ideal.mem_comap]
    show (∀ x' (hx' : x' ∈ ν ⁻¹ᵁ U), SectionsImage.stalkToField Mn x'
      ((Zn.presheaf.germ _ x' hx').hom ((ν.app U).hom g)) ∈ Jb (Mn.stalkSubalgebra x')) ↔ _
    refine forall_congr' fun x' => forall_congr' fun hx' => ?_
    rw [SectionsImage.stalkToField_germ]
    have e : SectionsImage.sectionsToField Mn (ν ⁻¹ᵁ U) (SectionsImage.genericPoint_mem_of_mem hx') ((ν.app U).hom g) = SectionsImage.sectionsToField M U hη g :=
      sectionsToField_app_eq M Mn ν hC hη _ g
    rw [e]
  rw [idealEqSpanAffineSections k Z M _ ⟨U, hU⟩ hη x hx]
  show ((Submodule.span (M.stalkSubalgebra x) _ : Submodule (M.stalkSubalgebra x) K) : Set K) = (Submodule.span (M.stalkSubalgebra x) E : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have h1 : SectionsImage.sectionsToField M U hη g ∈ Submodule.span (SectionsImage.sectionsImage Mn (ν ⁻¹ᵁ U) hη') E := by
      apply SectionsImage.mem_span_sectionsImage_of_forall Mn hW
      intro x' hx'
      rw [← hJE x' hx']
      exact (key g).1 hg x' hx'
    have h2 : ∀ w ∈ Submodule.span (SectionsImage.sectionsImage Mn (ν ⁻¹ᵁ U) hη') E,
        ∀ h ∈ normalization (SectionsImage.sectionsImage M U hη), h * w ∈ Submodule.span (M.stalkSubalgebra x) E := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem e he => exact fun h hh => Submodule.subset_span (hEn h hh e he)
      | zero => exact fun h _ => by rw [mul_zero]; exact zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => exact fun h hh => by rw [mul_add]; exact add_mem (ih₁ h hh) (ih₂ h hh)
      | smul s w _ ih =>
        intro h hh
        show h * ((s : K) * w) ∈ _
        rw [← mul_assoc]
        exact ih _ (mul_mem hh (mem_normalization_sectionsImage M Mn ν hC hU hη hη' s.2))
    simpa using h2 _ h1 1 (one_mem _)
  · rw [Submodule.span_le]
    intro e he
    obtain ⟨g, rfl⟩ := hESubSectionsImage he
    refine Submodule.subset_span ⟨g, (key g).2 fun x' hx' => ?_, rfl⟩
    rw [hJE x' hx']
    exact Submodule.subset_span he

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isFractionSubalgebra_sectionsImage {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) : IsFractionSubalgebra (SectionsImage.sectionsImage M U hη) := by
  intro z
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, e⟩ := SectionsImage.exists_mul_eq_of_mem_stalkSubalgebra M hU hη (SectionsImage.functionFieldMap_mem_stalkSubalgebra_genericPoint M w)
  exact ⟨SectionsImage.sectionsToField M U hη a, ⟨a, rfl⟩, SectionsImage.sectionsToField M U hη b, ⟨b, rfl⟩, SectionsImage.sectionsToField_ne_zero M _ hb,
      by rw [← e, mul_div_cancel_right₀ _ (SectionsImage.sectionsToField_ne_zero M _ hb)]⟩

variable {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']

theorem exists_pow_uniformizer_mem_ideal {Z : Scheme.{u}} [IsIntegral Z] (M : SeparatedModel Z vk K) (pz : Z ⟶ Spec (CommRingCat.of O')) {ϖ' : O'}
    (hϖ : Irreducible ϖ') (e : Z.IdealSheafData) (he : ∀ y ∈ e.support, pz y = IsLocalRing.closedPoint O')
    (U : Z.affineOpens) (hη : genericPoint Z ∈ (U : Z.Opens)) :
    ∃ m : ℕ, M.baseFunction pz ϖ' ^ m ∈ SectionsImage.sectionsToField M U hη '' (e.ideal U : Set Γ(Z, U)) := by
  have hrad : constantsToSections pz U ϖ' ∈ (e.ideal U).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hIp, hp⟩
    by_contra hg
    let P : PrimeSpectrum Γ(Z, U) := ⟨p, hp⟩
    have hy := SectionsImage.fromSpec_mem U.2 P
    set x := U.2.fromSpec P
    have hinv := SectionsImage.inv_mem_stalkSubalgebra_fromSpec M U.2 P hy hg
    have hgx : IsUnitIn (M.stalkSubalgebra x) (M.baseFunction pz ϖ') := by
      rw [← sectionsToField_constantsToSections M pz U (SectionsImage.genericPoint_mem_of_mem hy) ϖ']
      refine ⟨SectionsImage.sectionsToField_mem_stalkSubalgebra M hy _, fun h0 => ?_, hinv⟩
      exact hg (by rw [SectionsImage.sectionsToField_injective M _ _ (h0.trans (map_zero _).symm)]; exact p.zero_mem)
    have hns : x ∉ e.support := fun hs => (isUnitIn_baseFunction_uniformizer_iff_ne_closedPoint M pz hϖ x).1 hgx (he x hs)
    have hz : x ∉ Z.zeroLocus (U := (U : Z.Opens)) (e.ideal U) := fun h =>
      hns ((e.mem_support_iff_of_mem (U := U) hy).mpr h)
    rw [Scheme.zeroLocus_def] at hz
    simp only [Set.mem_iInter, not_forall] at hz
    obtain ⟨a, ha, hxa⟩ := hz
    have hu : IsUnit ((Z.presheaf.germ (U : Z.Opens) x hy).hom a) :=
      (Z.mem_basicOpen a x hy).mp (by simpa using hxa)
    have hU' : IsUnitIn (M.stalkSubalgebra x) (SectionsImage.sectionsToField M U (SectionsImage.genericPoint_mem_of_mem hy) a) := by
      rw [← SectionsImage.stalkToField_germ M x (U : Z.Opens) hy]; exact (SectionsImage.isUnitIn_stalkToField_iff M x _).2 hu
    obtain ⟨a', b', hb', hab⟩ := SectionsImage.exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M U.2 P hy hU'.2.2
    have hb'' : b' = a * a' := by
      apply SectionsImage.sectionsToField_injective M _ (SectionsImage.genericPoint_mem_of_mem hy)
      rw [map_mul, ← hab, ← mul_assoc, mul_inv_cancel₀ hU'.2.1, one_mul]
    exact hb' (by rw [hb'']; exact Ideal.mul_mem_right a' p (hIp ha))
  obtain ⟨m, hm⟩ := hrad
  exact ⟨m, _, hm, by rw [map_pow, sectionsToField_constantsToSections]⟩

variable {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] (M : SeparatedModel Z vk K) (Mn : SeparatedModel Zn vk K) (ν : Zn ⟶ Z)
  (g : K) (J : IdealSheaf vk K) (e : Z.IdealSheafData)

structure Chart where
  U : Z.affineOpens
  hη : genericPoint Z ∈ (U : Z.Opens)
  S : Set K
  s₀ : ℕ
  d₀ : ℕ
  m : ℕ
  gA : g ∈ SectionsImage.sectionsImage M U hη
  Sfin : S.Finite
  Ssub : S ⊆ normalization (SectionsImage.sectionsImage M U hη)
  Sgen : ∀ R ∈ spec (normalization (SectionsImage.sectionsImage M U hη)), J R = span R S
  hsub : spec (normalization (SectionsImage.sectionsImage M U hη)) ⊆ Mn.stalkSpace
  ptn : ∀ x' : Zn, ν x' ∈ (U : Z.Opens) → Mn.stalkSubalgebra x' ∈ spec (normalization (SectionsImage.sectionsImage M U hη))
  cond : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span (SectionsImage.sectionsImage M U hη) {g} ^ s : Submodule (SectionsImage.sectionsImage M U hη) K) : Set K),
    ∀ h ∈ normalization (SectionsImage.sectionsImage M U hη), x * h ∈ SectionsImage.sectionsImage M U hη
  npow : ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → normalizedBlowupChart (normalization (SectionsImage.sectionsImage M U hη)) S a =
    Algebra.adjoin vk.integer ((normalization (SectionsImage.sectionsImage M U hη) : Set K) ∪
      (fun f => f / a ^ d) '' integralClosureSpanPow (normalization (SectionsImage.sectionsImage M U hη)) S d)
  em : g ^ m ∈ SectionsImage.sectionsToField M U hη '' (e.ideal U : Set Γ(Z, U))
  pw : ∃ n, g ^ n ∈ Submodule.span (normalization (SectionsImage.sectionsImage M U hη)) S

theorem exists_chart_mem_affineOpen (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) [IsFinite ν] [IsLocallyNoetherian Zn] (hC : IsCompatible M Mn ν)
    (hnc : ∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) (κ : O' ≃+* vk.integer) (pz : Z ⟶ Spec (CommRingCat.of O'))
    [LocallyOfFiniteType pz] (hfn : ∀ y : O', M.baseFunction pz y = algebraMap k K (κ y : k)) {ϖ' : O'}
    (hϖ : Irreducible ϖ') (hnor : ∀ x : Z, pz x ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed (M.stalkSubalgebra x))
    (Jn : Zn.IdealSheafData) (N : ℕ) (hN : ∀ x, M.baseFunction pz ϖ' ^ N ∈ Mn.idealOfIdealSheaf Jn (Mn.stalkSubalgebra x))
    (he : ∀ y ∈ e.support, pz y = IsLocalRing.closedPoint O') (y : Z) :
    ∃ ch : Chart M Mn ν (M.baseFunction pz ϖ') (Mn.idealOfIdealSheaf Jn) e, y ∈ (ch.U : Z.Opens) := by
  obtain ⟨U, hU, hy⟩ := SectionsImage.exists_isAffineOpen_mem y
  have hη : genericPoint Z ∈ U := SectionsImage.genericPoint_mem_of_mem hy
  have hη' := genericPoint_mem_preimage M Mn ν hC hη
  have hU' : IsAffineOpen (ν ⁻¹ᵁ U) := hU.preimage ν
  have hAn := normalization_sectionsImage_eq M Mn ν hC hnc hU hη hη'
  obtain ⟨S, hSf, hSA, -, hSg⟩ := exists_finite_generators_idealOfIdealSheaf Mn Jn ⟨ν ⁻¹ᵁ U, hU'⟩ hη'
  have hFG := sectionsImage_fg_of_locallyOfFiniteType M κ pz hfn hU hη
  have hFr := isFractionSubalgebra_sectionsImage M hU hη
  have hgA := baseFunction_mem_sectionsImage M pz U hη ϖ'
  obtain ⟨s₀, hs₀⟩ := exists_pow_span_mul_normalization_mem hK (SectionsImage.sectionsImage M U hη) {M.baseFunction pz ϖ'} hFG hFr (Set.finite_singleton _)
    (Set.singleton_subset_iff.2 hgA) (by
      rintro R hR ⟨g', hg', hu⟩ z hz
      obtain ⟨x, hx, rfl⟩ := SectionsImage.exists_stalkSubalgebra_eq_of_mem_spec M hU hη hR
      rw [Set.mem_singleton_iff] at hg'
      subst hg'
      exact Desingularization.SemistableReduction.TerminalPresentations.Basics.Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.isFractionSubalgebra_stalkSubalgebra M.toValuedFunctionFieldModel x) (hnor x ((isUnitIn_baseFunction_uniformizer_iff_ne_closedPoint M pz hϖ x).1 hu)) z hz)
  obtain ⟨d₀, hd₀⟩ := exists_normalizedBlowupChart_eq_adjoin_integralClosure hK (normalization (SectionsImage.sectionsImage M U hη)) S (hK.nf _ hFG hFr).1 hSf (hAn ▸ hSA)
  obtain ⟨m, hm⟩ := exists_pow_uniformizer_mem_ideal M pz hϖ e he ⟨U, hU⟩ hη
  refine ⟨⟨⟨U, hU⟩, hη, S, s₀, d₀, m, hgA, hSf, hAn ▸ hSA, fun R hR => ?_, fun R hR => ?_, fun x' hx' => ?_, hs₀, hd₀, hm,
    ⟨N, ?_⟩⟩, hy⟩
  · rw [hAn] at hR
    obtain ⟨x', hx', rfl⟩ := SectionsImage.exists_stalkSubalgebra_eq_of_mem_spec Mn hU' hη' hR
    exact hSg x' hx'
  · rw [hAn] at hR
    obtain ⟨x', -, rfl⟩ := SectionsImage.exists_stalkSubalgebra_eq_of_mem_spec Mn hU' hη' hR
    exact ⟨x', rfl⟩
  · rw [hAn]; exact SectionsImage.stalkSubalgebra_mem_spec Mn hU' hx'
  · rw [hAn]
    exact SectionsImage.mem_span_sectionsImage_of_forall Mn hU' hη' fun x' hx' => by rw [← hSg x' hx']; exact hN x'

variable {M Mn ν g J e}

theorem exists_uniform_bounds_of_forall_exists_chart [CompactSpace Z] (hch : ∀ y : Z, ∃ ch : Chart M Mn ν g J e, y ∈ (ch.U : Z.Opens)) :
    ∃ s d : ℕ, 0 < d ∧ ∀ y : Z, ∃ ch : Chart M Mn ν g J e, y ∈ (ch.U : Z.Opens) ∧ ch.s₀ + ch.m ≤ s ∧ ch.d₀ ≤ d := by
  choose ch hy using hch
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Z => (((ch x).U : Z.Opens) : Set Z))
    (fun x => ((ch x).U : Z.Opens).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hy y⟩)
  refine ⟨t.sup fun x => (ch x).s₀ + (ch x).m, max 1 (t.sup fun x => (ch x).d₀),
    Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun y => ?_⟩
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨ch i, hyi, Finset.le_sup (f := fun x => (ch x).s₀ + (ch x).m) hi,
    le_max_of_le_right (Finset.le_sup (f := fun x => (ch x).d₀) hi)⟩

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] {M : SeparatedModel Z vk K} {Mn : SeparatedModel Zn vk K} {ν : Zn ⟶ Z}
  {g : K} {J : IdealSheaf vk K} {e : Z.IdealSheafData}

noncomputable def Chart.centerPowMulClosurePow (ch : Chart M Mn ν g J e) (s d : ℕ) : Set K :=
  spanPowMulIntegralClosureSpanPow (SectionsImage.sectionsImage M ch.U ch.hη) (normalization (SectionsImage.sectionsImage M ch.U ch.hη)) {g} ch.S s d

theorem isNormal_normalization (A : Subalgebra vk.integer K) : IsNormal (normalization A) := fun z hz => Desingularization.SemistableReduction.TerminalPresentations.Basics.Normalization.mem_normalization_of_isIntegral A z hz

theorem centerPowMulClosurePow_subset_sectionsImage (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) (ch : Chart M Mn ν g J e) {s d : ℕ} (hs : ch.s₀ ≤ s) :
    ch.centerPowMulClosurePow s d ⊆ SectionsImage.sectionsImage M ch.U ch.hη := by
  rintro f ⟨x, hx, h, hh, rfl⟩
  exact ch.cond s hs x hx h (integralClosureSpanPow_subset hK (isNormal_normalization _) ch.Ssub d hh)

theorem mul_mem_centerPowMulClosurePow_of_mem_normalization (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) (ch : Chart M Mn ν g J e) (s d : ℕ) :
    ∀ h ∈ normalization (SectionsImage.sectionsImage M ch.U ch.hη), ∀ e ∈ ch.centerPowMulClosurePow s d, h * e ∈ ch.centerPowMulClosurePow s d := by
  rintro h hh _ ⟨x, hx, h', hh', rfl⟩
  refine ⟨x, hx, h * h', ?_, by ring⟩
  set A := normalization (SectionsImage.sectionsImage M ch.U ch.hη)
  have h2 : h * h' ∈ span A (integralClosureSpanPow A ch.S d) := by
    have := Submodule.smul_mem (Submodule.span A (integralClosureSpanPow A ch.S d)) (⟨h, hh⟩ : A) (Submodule.subset_span hh')
    rwa [Subalgebra.smul_def] at this
  unfold integralClosureSpanPow at h2 ⊢
  rwa [hK.iclSpan.1] at h2

theorem principalPowMulIntegralClosurePow_eq_span (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) (ch : Chart M Mn ν g J e) (s d : ℕ) (x' : Zn) (hx' : ν x' ∈ (ch.U : Z.Opens)) :
    principalPowMulIntegralClosurePow g J s d (Mn.stalkSubalgebra x') = span (Mn.stalkSubalgebra x') (ch.centerPowMulClosurePow s d) :=
  localSpanPowMulIntegralClosurePow_of_integralClosureProperties hK _ _ (Mn.stalkSubalgebra x') {g} ch.S s d (principalIdeal g) J (Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.NormalizationMonotonicity.le_normalization _) (ch.ptn x' hx')
    (Set.singleton_subset_iff.2 ch.gA) ch.Ssub rfl (ch.Sgen _ (ch.ptn x' hx'))

theorem idealOfIdealSheaf_map_eq_chart_span (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) [IsFinite ν] (hC : IsCompatible M Mn ν) {s d : ℕ} (hJb : SectionsImage.IsLocallyFinitelyGenerated Mn (principalPowMulIntegralClosurePow g J s d))
    (ch : Chart M Mn ν g J e) (hs : ch.s₀ ≤ s) {y : Z} (hy : y ∈ (ch.U : Z.Opens)) :
    M.idealOfIdealSheaf ((SectionsImage.idealSheaf Mn hJb).map ν) (M.stalkSubalgebra y) = span (M.stalkSubalgebra y) (ch.centerPowMulClosurePow s d) :=
  idealOfIdealSheaf_map_eq_span_of_preimage M Mn ν hC _ hJb ch.U.2 ch.hη _ (centerPowMulClosurePow_subset_sectionsImage hK ch hs) (mul_mem_centerPowMulClosurePow_of_mem_normalization hK ch s d) (fun x' hx' => principalPowMulIntegralClosurePow_eq_span hK ch s d x' hx') y hy

theorem mem_normalizedBlowup_of_mem_spec_adjoin (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) (hg0 : g ≠ 0) (ch : Chart M Mn ν g J e) {s d : ℕ} (hs : ch.s₀ ≤ s) (hd : ch.d₀ ≤ d)
    (hd0 : 0 < d) {y : Z} (hy : y ∈ (ch.U : Z.Opens)) {L : Set K} (hL : L = span (M.stalkSubalgebra y) (ch.centerPowMulClosurePow s d)) {j : K}
    {T : Subalgebra vk.integer K} (hj : j ∈ L) (hj0 : j ≠ 0)
    (hT : T ∈ spec (Algebra.adjoin vk.integer ((M.stalkSubalgebra y : Set K) ∪ (fun f => f / j) '' L))) :
    T ∈ normalizedBlowup Mn.stalkSpace J := by
  subst hL
  obtain ⟨j', hj', hj'0, hT'⟩ := blowupChartOfLocalRingFromChart_of_integralClosureProperties hK (SectionsImage.sectionsImage M ch.U ch.hη) (M.stalkSubalgebra y) T (ch.centerPowMulClosurePow s d) j
    (SectionsImage.stalkSubalgebra_mem_spec M ch.U.2 hy) (centerPowMulClosurePow_subset_sectionsImage hK ch hs) hj hj0 hT
  have hpr : ∀ a ∈ ch.S, a ≠ 0 → ∀ T' ∈ spec (normalizedBlowupChart (normalization (SectionsImage.sectionsImage M ch.U ch.hη)) ch.S a),
      ∃ g' ∈ ({g} : Set K), g' ≠ 0 ∧ span T' {g} = span T' {g'} :=
    fun _ _ _ _ _ => ⟨g, rfl, hg0, rfl⟩
  obtain ⟨a, ha, ha0, hTa⟩ := blowupLocalRingMemSpecChart_of_integralClosureProperties hK _ _ T ch.S {g} j' d s (Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.NormalizationMonotonicity.le_normalization _) ch.Sfin ch.Ssub
    hd0 (Set.singleton_subset_iff.2 ch.gA) (ch.npow d hd) (centerPowMulClosurePow_subset_sectionsImage hK ch hs) hpr hj' hj'0 hT'
  exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hK.base ch.hsub ch.Sgen ha ha0 hTa).1

theorem span_singleton_pow (A : Subalgebra vk.integer K) (g : K) (n : ℕ) :
    (Submodule.span A {g} ^ n : Submodule A K) = Submodule.span A {g ^ n} := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem exists_eq_pow_exceptionalExponent_mul_of_mem (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) (ch : Chart M Mn ν g J e) {s d : ℕ} (hs : ch.s₀ + ch.m ≤ s) :
    ∀ f ∈ ch.centerPowMulClosurePow s d, ∃ a ∈ SectionsImage.sectionsImage M ch.U ch.hη, f = g ^ ch.m * a := by
  rintro _ ⟨x, hx, h, hh, rfl⟩
  set A := SectionsImage.sectionsImage M ch.U ch.hη
  have hx' : x ∈ (Submodule.span A {g ^ s} : Submodule A K) := by
    rw [← span_singleton_pow]; exact hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  have hx2 : (r : K) * g ^ (s - ch.m) ∈ ((Submodule.span A {g} ^ (s - ch.m) : Submodule A K) : Set K) := by
    show _ ∈ (Submodule.span A {g} ^ (s - ch.m) : Submodule A K)
    rw [span_singleton_pow]
    exact Submodule.mem_span_singleton.2 ⟨r, by simp only [Subalgebra.smul_def, smul_eq_mul]⟩
  refine ⟨(r : K) * g ^ (s - ch.m) * h, ch.cond _ (by omega) _ hx2 h (integralClosureSpanPow_subset hK (isNormal_normalization _) ch.Ssub d hh), ?_⟩
  rw [Subalgebra.smul_def]
  have e2 : g ^ s = g ^ ch.m * g ^ (s - ch.m) := by rw [← pow_add]; congr 1; omega
  rw [e2]; ring

theorem one_mem_span_centerPowMulClosurePow_of_isUnitIn (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) (ch : Chart M Mn ν g J e) (s d : ℕ) {y : Z} (hu : IsUnitIn (M.stalkSubalgebra y) g) :
    (1 : K) ∈ span (M.stalkSubalgebra y) (ch.centerPowMulClosurePow s d) := by
  obtain ⟨n, hn⟩ := ch.pw
  have hf := pow_mul_pow_mem_spanPowMulIntegralClosureSpanPow hK (O := SectionsImage.sectionsImage M ch.U ch.hη) hn s d
  have hfinv : (g ^ s * (g ^ n) ^ d)⁻¹ ∈ M.stalkSubalgebra y := by
    simp only [mul_inv, ← inv_pow]
    exact mul_mem (pow_mem hu.2.2 _) (pow_mem (pow_mem hu.2.2 _) _)
  have hf0 : g ^ s * (g ^ n) ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hu.2.1) (pow_ne_zero _ (pow_ne_zero _ hu.2.1))
  have h1 := Submodule.smul_mem (Submodule.span (M.stalkSubalgebra y) (ch.centerPowMulClosurePow s d)) (⟨_, hfinv⟩ : M.stalkSubalgebra y) (Submodule.subset_span hf)
  have e1 : ((⟨_, hfinv⟩ : M.stalkSubalgebra y) • (g ^ s * (g ^ n) ^ d) : K) = 1 := by
    rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hf0
  rw [e1] at h1
  exact h1

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_of_idealOfIdealSheaf_subset {S : Scheme.{u}} [IsIntegral S] (N : SeparatedModel S vk K) (I I' : S.IdealSheafData)
    (h : ∀ y, N.idealOfIdealSheaf I (N.stalkSubalgebra y) ⊆ N.idealOfIdealSheaf I' (N.stalkSubalgebra y)) : I ≤ I' := by
  refine Scheme.IdealSheafData.le_def.2 fun U a ha => ?_
  by_cases hη : genericPoint S ∈ (U : S.Opens)
  · have hT : SectionsImage.sectionsToField N U hη '' (I'.ideal U : Set Γ(S, U)) ⊆ SectionsImage.sectionsImage N U hη := by
      rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
    have h1 : SectionsImage.sectionsToField N U hη a ∈ Submodule.span (SectionsImage.sectionsImage N U hη) (SectionsImage.sectionsToField N U hη '' (I'.ideal U : Set Γ(S, U))) :=
      SectionsImage.mem_span_sectionsImage_of_forall N U.2 hη fun x hx => by
        have h2 := h x
        rw [idealEqSpanAffineSections k S N I U hη x hx, idealEqSpanAffineSections k S N I' U hη x hx] at h2
        exact h2 (Submodule.subset_span ⟨a, ha, rfl⟩)
    have h2 := SectionsImage.mem_ideal_span_preimage_of_mem_span N hη hT h1
    rwa [Set.preimage_image_eq _ (SectionsImage.sectionsToField_injective N U hη), Ideal.span_eq] at h2
  · have hU : (U : S.Opens) = ⊥ := eq_bot_iff.2 fun x hx => (hη (SectionsImage.genericPoint_mem_of_mem hx)).elim
    have : Subsingleton Γ(S, (U : S.Opens)) := by rw [hU]; infer_instance
    rw [Subsingleton.elim a 0]; exact zero_mem _

end

end Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart.PrincipalCenter
