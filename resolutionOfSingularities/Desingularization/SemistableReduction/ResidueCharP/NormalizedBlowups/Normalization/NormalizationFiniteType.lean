import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.NormalizationIntegrallyClosed
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : ValuedFunctionFieldModel S vk K)

theorem exists_fg_isFractionSubalgebra_sections {O' : Type u} [CommRing O'] (κ : O' ≃+* vk.integer) (pz : S ⟶ Spec (CommRingCat.of O'))
    [LocallyOfFiniteType pz] (hfn : ∀ y : O', M.baseFunction pz y = algebraMap k K (κ y : k))
    {U : S.Opens} (hne : genericPoint S ∈ U) (hU : IsAffineOpen U) :
    ∃ A : Subalgebra vk.integer K, (∀ y, y ∈ A ↔ ∃ a, sectionsToField M hne a = y) ∧ A.FG ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra A := by
  have hft := pz.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of O'))) hU (show U ≤ pz ⁻¹ᵁ ⊤ from le_top)
  set β : O' →+* Γ(S, U) := (pz.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom with hβ
  have hβft : β.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of O')).hom.hom y, by simp⟩)
  have hρβ : ∀ y, sectionsToField M hne (β y) = M.baseFunction pz y := by
    intro y
    simp only [sectionsToField, β, RingHom.comp_apply, Scheme.Hom.appLE, ValuedFunctionFieldModel.baseFunction]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  let A : Subalgebra vk.integer K :=
    { (sectionsToField M hne).range with
      algebraMap_mem' := fun c => ⟨β (κ.symm c), by rw [hρβ, hfn, κ.apply_symm_apply]; rfl⟩ }
  have hA : ∀ y, y ∈ A ↔ ∃ a, sectionsToField M hne a = y := fun y => Iff.rfl
  letI aβ : Algebra O' Γ(S, U) := β.toAlgebra
  obtain ⟨t₁, ht₁⟩ := (show Algebra.FiniteType O' Γ(S, U) from hβft).out
  classical
  refine ⟨A, hA, ⟨t₁.image (sectionsToField M hne), le_antisymm (Algebra.adjoin_le fun x hx => ?_) ?_⟩, fun z => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    have ha : a ∈ Algebra.adjoin O' (t₁ : Set Γ(S, U)) := ht₁ ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap y =>
      have e : sectionsToField M hne (algebraMap O' Γ(S, U) y) = algebraMap vk.integer K (κ y) := (hρβ y).trans (hfn y)
      rw [e]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · obtain ⟨a, b, hb, rfl⟩ := exists_sectionsToField_div_eq M hne hU z
    exact ⟨_, (hA _).2 ⟨a, rfl⟩, _, (hA _).2 ⟨b, rfl⟩, hb, rfl⟩

theorem integralClosureFiniteOnAffine_of_locallyOfFiniteType (hNF : NormalizationFiniteIn vk K) {O' : Type u} [CommRing O'] (κ : O' ≃+* vk.integer) (pz : S ⟶ Spec (CommRingCat.of O'))
    [LocallyOfFiniteType pz] (hfn : ∀ y : O', M.baseFunction pz y = algebraMap k K (κ y : k)) : IntegralClosureFiniteOnAffine M := by
  intro U hne hU
  letI := (sectionsToField M hne).toAlgebra
  obtain ⟨A, hA, hfg, hfrac⟩ := exists_fg_isFractionSubalgebra_sections M κ pz hfn hne hU
  obtain ⟨-, T, hT, hTeq⟩ := hNF A hfg hfrac
  letI : Algebra Γ(S, U) A := ((sectionsToField M hne).codRestrict A.toSubring fun a => (hA _).2 ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower Γ(S, U) A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsurj : Function.Surjective (algebraMap Γ(S, U) A) := fun y => by
    obtain ⟨a, ha⟩ := (hA _).1 y.2
    exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsIntegral Γ(S, U) A := ⟨fun y => by
    obtain ⟨a, rfl⟩ := hsurj y
    exact isIntegral_algebraMap⟩
  have hint : ∀ z : K, IsIntegral Γ(S, U) z ↔ IsIntegral A z :=
    fun z => ⟨IsIntegral.tower_top, isIntegral_trans z⟩
  have hsub : Subalgebra.toSubmodule (integralClosure Γ(S, U) K) = Submodule.span Γ(S, U) T := by
    rw [← Submodule.restrictScalars_span Γ(S, U) A hsurj T]
    ext z
    rw [Subalgebra.mem_toSubmodule, mem_integralClosure_iff, hint, Submodule.restrictScalars_mem,
      ← Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff, ← SetLike.mem_coe, hTeq]
    rfl
  have : Module.Finite Γ(S, U) (Subalgebra.toSubmodule (integralClosure Γ(S, U) K)) :=
    Module.Finite.iff_fg.mpr (hsub ▸ Submodule.fg_span hT)
  exact this

end Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel
universe u

theorem normalizationIsFinite : NormalizationIsFinite.{u} := by
  intro k _ vk _ O' _ _ _ κ Z _ pz _ _ _ Ks _ _ M hK hfn
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated pz
  exact exists_finite_normalization_of_integralClosureFiniteOnAffine Z M (integralClosureFiniteOnAffine_of_locallyOfFiniteType M hK.nf κ pz hfn)

end Desingularization.SemistableReduction.LevelIdeals
