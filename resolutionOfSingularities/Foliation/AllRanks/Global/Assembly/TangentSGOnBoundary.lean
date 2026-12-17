import Foliation.AllRanks.Global.Assembly.TangentSGSplitAtBoundary
import Foliation.AllRanks.Global.Assembly.DivisorialSpanCriterionProof
import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecFirstClauses
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodOfCoefficientBound
import Foliation.AllRanks.Local.Slicing.SliceExtensionFreeAtCompletion
import Foliation.AllRanks.Local.Slicing.SliceExistence
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.GoodLocus.RegularClosedPointOnModel

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable def restrictDerivation (B : Subalgebra k E) (θ : Derivation k E E) (hθ : ∀ b ∈ B, θ b ∈ B) :
    Derivation k B B :=
  Derivation.mk'
    { toFun := fun z => ⟨θ z, hθ z z.2⟩
      map_add' := fun x y => Subtype.ext (map_add θ (x : E) y)
      map_smul' := fun c x => Subtype.ext (θ.map_smul c (x : E)) }
    (fun x y => Subtype.ext (by
      show θ ((x : E) * y) = (x : E) * θ y + (y : E) * θ x
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]))

theorem restrictDerivation_coe (B : Subalgebra k E) (θ : Derivation k E E) (hθ : ∀ b ∈ B, θ b ∈ B) (z : B) :
    ((restrictDerivation B θ hθ z : B) : E) = θ z := rfl

theorem foliationLogDerivationExtensions_subset_derivationExtensions (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (D : Subalgebra k E)
    (P : Set E) (Bq : Subalgebra k E) {r : ℕ} (x : Fin r → Bq)
    (hPL : ∀ θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D P, (∀ b ∈ Bq, θ b ∈ Bq) ∧ ∀ l, ∃ b ∈ Bq, θ (x l : E) = b * x l) :
    InvariantIdeals.foliationLogDerivationExtensions K F D P ⊆ InvariantIdeals.derivationExtensions K F Bq (logFoliationOn K F Bq x) := by
  intro θ hθ
  obtain ⟨hpres, hlog⟩ := hPL θ hθ
  refine ⟨hθ.1, restrictDerivation Bq θ hpres, ?_, fun c => rfl⟩
  rw [logFoliationOn, Submodule.mem_inf]
  refine ⟨fun l => ?_, ⟨θ, hθ.1, fun s => rfl⟩⟩
  obtain ⟨b, hb, hbe⟩ := hlog l
  exact Ideal.mem_span_singleton'.2 ⟨⟨b, hb⟩, Subtype.ext (by rw [Subalgebra.coe_mul]; exact hbe.symm)⟩

theorem latticesInValuationSpans_of_field_eq_fractionFieldIn (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (D : Subalgebra k E)
    (P : Set E) (hG : InvariantIdeals.LatticesInValuationSpans K F D P) (M : IntermediateField k E) (hM : M = InvariantIdeals.fractionFieldIn D)
    (μ : AddValuation M (WithTop ℤ)) (hdiv : IsDivisorial k μ) (hD : ∀ y ∈ D, y ∈ InvariantIdeals.valuationRingIn M μ)
    (hP : ∀ y ∈ P, y ∈ InvariantIdeals.valuationMaximalIdealIn M μ) :
    InvariantIdeals.foliationValuationLattice K F M μ ⊆ InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn M μ) (InvariantIdeals.foliationLogDerivationExtensions K F D P) := by
  subst hM
  exact hG μ ⟨hdiv, hD, hP⟩

set_option maxHeartbeats 2000000 in

theorem tangentModuleStronglyGoodOnBoundary : TangentModuleStronglyGoodOnBoundary.{u} := by
  intro R P k E _ _ _ _ _ _ K F L D hD f Bq r x H hPL hsp hB p _ hfp
  obtain ⟨hR, hP, hK, hF, hKL, hDi, hDL, hLf, hDK, hf0, hσ, -, hG, -, hDB, hBfg, -, hloc, -, -⟩ := H
  have hKD : K ≤ InvariantIdeals.fractionFieldIn D := by
    intro z hz
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hLf z (hKL hz)
    exact div_mem (IntermediateField.subset_adjoin k _ ha) (IntermediateField.subset_adjoin k _ hb)
  have hBfr : ∀ z ∈ Bq, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨m, hm⟩ := Ideal.exists_maximal Bq
    haveI := hm.isPrime
    have hO : Curves.GaloisCharts.IsLocalRingOfPiece k Bq (localizationAt Bq m) := ⟨m, hm.isPrime, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq m⟩
    have hzO : z ∈ localizationAt Bq m := Algebra.subset_adjoin ⟨⟨z, hz⟩, 1, fun h1 => hm.ne_top
      ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
    exact resolvedLocalRingsInFractionField R hR P hP k E K hK D hD hDi hDK f hf0 hσ _ (hloc _ hO) z hzO
  have hfrEq : InvariantIdeals.fractionFieldIn Bq = InvariantIdeals.fractionFieldIn D := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.2
      intro z hz
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hBfr z hz
      exact div_mem (IntermediateField.subset_adjoin k _ ha) (IntermediateField.subset_adjoin k _ hb)
    · exact IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.subset_adjoin k _ (hDB hz)
  letI : Algebra Bq (InvariantIdeals.fractionFieldIn Bq) := (toFractionFieldIn Bq).toAlgebra
  haveI : IsFractionRing Bq (InvariantIdeals.fractionFieldIn Bq) :=
    InvariantIdeals.algebraOfLe_isFractionRing (InvariantIdeals.fractionFieldIn Bq) Bq (fun a ha => IntermediateField.subset_adjoin k _ ha)
      (fun x hx => InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn x hx)
  haveI : IsScalarTower k Bq (InvariantIdeals.fractionFieldIn Bq) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k Bq := (Subalgebra.fg_iff_finiteType Bq).1 hBfg
  have hp : p.IsPrime := inferInstance
  have hreg : IsRegularLocalRing (Localization.AtPrime p) := by
    have h3 := resolvedLocalRingsRegular R hR P hP k E K hK D hD hDi hDK f hf0 hσ
    have hmemO : localizationAt Bq p ∈ principalizedResolutionLocalRings R P k D hD f :=
      hloc _ ⟨p, hp, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq p⟩
    haveI := h3 _ hmemO
    letI := (Subalgebra.inclusion (Local.Slicing.le_localizationAt Bq p hp)).toRingHom.toAlgebra
    haveI := Local.Slicing.isLocalization_localizationAt Bq p hp
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.primeCompl (localizationAt Bq p) (Localization.AtPrime p)).toRingEquiv
  obtain ⟨b⟩ := hB
  haveI : Module.Free Bq (logFoliationOn K F Bq x) := Module.Free.of_basis b
  haveI : Module.Finite Bq (logFoliationOn K F Bq x) := Module.Finite.of_basis b
  have hinv : Local.GoodLocus.IsInvolutive (logFoliationOn K F Bq x) :=
    Local.Slicing.isInvolutive_logFoliationOn K F (fun θ hθ η hη => Local.Slicing.lie_mem_extendedFoliation hF hθ hη) Bq x
  refine Local.GoodLocus.isStronglyGood_localizeDerivationModule_closedPoint_of_preservingDerivationsInValuationSpan k Bq (InvariantIdeals.fractionFieldIn Bq) p hreg (logFoliationOn K F Bq x) inferInstance inferInstance hinv ?_
  intro μ hdiv hcent
  apply preservingDerivationsInValuationSpan_of_lmu_subset_derivationSpan K F Bq (logFoliationOn K F Bq x) inf_le_right μ
  have hDO : ∀ y ∈ D, y ∈ InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn Bq) μ := fun y hy =>
    ⟨(toFractionFieldIn Bq ⟨y, hDB hy⟩).2, (hcent ⟨y, hDB hy⟩).1⟩
  have hfM : ∀ y ∈ ({(f : E)} : Set E), y ∈ InvariantIdeals.valuationMaximalIdealIn (InvariantIdeals.fractionFieldIn Bq) μ := by
    rintro y rfl
    obtain ⟨a, hap, hae⟩ := hfp
    rw [← hae]
    exact ⟨(toFractionFieldIn Bq a).2, ((hcent a).2).2 hap⟩
  exact (latticesInValuationSpans_of_field_eq_fractionFieldIn K F D _ hG.2 _ hfrEq μ hdiv hDO hfM).trans
    (derivationSpan_mono (foliationLogDerivationExtensions_subset_derivationExtensions K F D _ Bq x hPL))

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

theorem tangentModuleStronglyGoodOnBoundary_holds : TangentModuleStronglyGoodOnBoundary.{u} := tangentModuleStronglyGoodOnBoundary

end Foliation.AllRanks.Global.Assembly
