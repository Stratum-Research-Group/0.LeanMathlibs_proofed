import Foliation.AllRanks.Local.Slicing.SliceTranscendenceDegree
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D)

theorem o1_isNoetherian_isIntegrallyClosed_essFiniteType {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    IsNoetherianRing (chartIntersectBase P.chart) ∧ IsIntegrallyClosed (chartIntersectBase P.chart) ∧ Algebra.EssFiniteType k (chartIntersectBase P.chart) := by
  obtain ⟨-, -, -, -, hfg, hic, ⟨M, hM, -, hO⟩, -⟩ := hP.2.1
  rw [hO]
  haveI := hM
  letI : Algebra P.affineRing (localizationAt P.affineRing M) := (Subalgebra.inclusion (le_localizationAt P.affineRing M hM)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt P.affineRing M hM
  haveI : IsScalarTower k P.affineRing (localizationAt P.affineRing M) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k P.affineRing := (Subalgebra.fg_iff_finiteType _).1 hfg
  haveI : Algebra.EssFiniteType P.affineRing (localizationAt P.affineRing M) := Algebra.EssFiniteType.of_isLocalization _ M.primeCompl
  exact ⟨isNoetherianRing_localizationAt P.affineRing M hM hfg, isIntegrallyClosed_localizationAt P.affineRing M hM hic,
    Algebra.EssFiniteType.comp k P.affineRing (localizationAt P.affineRing M)⟩

theorem o1_le_scaledBoundaryNormalization_subalgebra : chartIntersectBase P.chart ≤ scaledBoundaryNormalization P.chart P.boundaryScale := fun _ hz => mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P hz

theorem scaledBoundaryNormalization_module_finite_chartIntersectBase {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    @Module.Finite (chartIntersectBase P.chart) (scaledBoundaryNormalization P.chart P.boundaryScale) _ _
      (Subalgebra.inclusion (o1_le_scaledBoundaryNormalization_subalgebra P)).toRingHom.toAlgebra.toModule := by
  classical
  obtain ⟨hnoeth, hic, -⟩ := o1_isNoetherian_isIntegrallyClosed_essFiniteType P hP
  have hOK : chartIntersectBase P.chart ≤ D.K.toSubalgebra := inf_le_right
  let K := D.K
  letI algOK : Algebra (chartIntersectBase P.chart) K := (Subalgebra.inclusion hOK).toRingHom.toAlgebra
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : FaithfulSMul (chartIntersectBase P.chart) K :=
    (faithfulSMul_iff_algebraMap_injective (chartIntersectBase P.chart) K).2 (Subalgebra.inclusion_injective hOK)
  haveI : IsFractionRing (chartIntersectBase P.chart) K := by
    refine IsFractionRing.of_field (chartIntersectBase P.chart) K fun z => ?_
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hP.1.satisfiesConditionsWithoutDensity.K_eq_fractions z z.2
    refine ⟨⟨a, mem_chartIntersectBase_of_mem_A P hP ha⟩, ⟨b, mem_chartIntersectBase_of_mem_A P hP hb⟩, Subtype.ext ?_⟩
    rw [he, IntermediateField.coe_div]; rfl
  haveI : IsScalarTower (chartIntersectBase P.chart) K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set s : Set E := Set.range (scaledBoundary P.chart P.boundaryScale) with hs
  let L := IntermediateField.adjoin K s
  have hsint : ∀ x ∈ s, IsIntegral K x := by
    rintro _ ⟨b, rfl⟩
    have h1 : IsIntegral (chartIntersectBase P.chart) (scaledBoundary P.chart P.boundaryScale b) := (zs_mem_scaledBoundaryNormalization P hP b).1
    exact h1.tower_top
  haveI : Finite s := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin hsint
  letI algOL : Algebra (chartIntersectBase P.chart) L := ((algebraMap K L).comp (algebraMap (chartIntersectBase P.chart) K)).toAlgebra
  haveI : IsScalarTower (chartIntersectBase P.chart) K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI algOs : Algebra (chartIntersectBase P.chart) (scaledBoundaryNormalization P.chart P.boundaryScale) := (Subalgebra.inclusion (o1_le_scaledBoundaryNormalization_subalgebra P)).toRingHom.toAlgebra
  have hOsL : ∀ x ∈ scaledBoundaryNormalization P.chart P.boundaryScale, x ∈ L := fun x hx => hx.2
  letI algsL : Algebra (scaledBoundaryNormalization P.chart P.boundaryScale) L :=
    { smul := fun a b => ⟨(a : E), hOsL _ a.2⟩ * b
      algebraMap := { toFun := fun a => ⟨(a : E), hOsL _ a.2⟩
                      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun _ _ => rfl }
  haveI : IsScalarTower (chartIntersectBase P.chart) (scaledBoundaryNormalization P.chart P.boundaryScale) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (chartIntersectBase P.chart) (chartIntersectBase P.chart) L := IsScalarTower.left _
  let jL : L →ₐ[chartIntersectBase P.chart] E :=
    { (IntermediateField.val L).toRingHom with commutes' := fun _ => rfl }
  haveI : IsIntegralClosure (scaledBoundaryNormalization P.chart P.boundaryScale) (chartIntersectBase P.chart) L := by
    refine ⟨by intro a b h; exact Subtype.ext (congrArg (fun z : L => (z : E)) h), fun {x} => ?_⟩
    constructor
    · intro hx
      have hxE : IsIntegral (chartIntersectBase P.chart) (x : E) := hx.map jL
      have hmem : (x : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := ⟨hxE, x.2⟩
      exact ⟨⟨x, hmem⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact (isIntegral_algHom_iff jL (fun a b h => Subtype.ext h)).1 y.2.1
  exact IsIntegralClosure.finite (chartIntersectBase P.chart) K L (scaledBoundaryNormalization P.chart P.boundaryScale)

theorem scaledBoundaryNormalization_essFiniteType {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : Algebra.EssFiniteType k (scaledBoundaryNormalization P.chart P.boundaryScale) := by
  letI : Algebra (chartIntersectBase P.chart) (scaledBoundaryNormalization P.chart P.boundaryScale) := (Subalgebra.inclusion (o1_le_scaledBoundaryNormalization_subalgebra P)).toRingHom.toAlgebra
  haveI := scaledBoundaryNormalization_module_finite_chartIntersectBase P hP
  haveI := (o1_isNoetherian_isIntegrallyClosed_essFiniteType P hP).2.2
  haveI : IsScalarTower k (chartIntersectBase P.chart) (scaledBoundaryNormalization P.chart P.boundaryScale) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.EssFiniteType.comp k (chartIntersectBase P.chart) (scaledBoundaryNormalization P.chart P.boundaryScale)

end Foliation.AllRanks.Local.Slicing
