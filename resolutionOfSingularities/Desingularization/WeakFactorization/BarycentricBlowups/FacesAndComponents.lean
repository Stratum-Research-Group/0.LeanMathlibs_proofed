import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.IntersectionCentre
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.WeakFactorization.ToroidalFans.SimplicialComplexes
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BarycentricBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem coordinate_mem_monomials {V : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hπ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V π) {R : Subalgebra k K}
    (hR : R ∈ V) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (i : Fin Cd.r) :
    (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  have hmem := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.coords_mem_and_nonunits_eq_and_radical_eq Cd hCd
  have hei : (Cd.e i : K) ∈ R := (hmem.1 i).1
  refine ⟨hei, Units.ne_zero _, ?_⟩
  intro f hf
  have hπR : π R ⊆ (R : Set K) :=
    (F.coherent_ideals.at_pt (isOpenSubspace_self F.normal_variety hXv) hπ hR).1
  have hrad : f ∈ _root_.Desingularization.LogRegularModels.radical R (π R) :=
    ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hmem.2.2.2.2] at hrad
  refine Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.radical_subset_of_mem_spanIn ?_ hrad
  have hprod : (∏ j, (Cd.e j : K)) = (Cd.e i : K) * ∏ j ∈ Finset.univ.erase i, (Cd.e j : K) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hrest : (∏ j ∈ Finset.univ.erase i, (Cd.e j : K)) ∈ R :=
    Subalgebra.prod_mem _ (fun j _ => (hmem.1 j).1)
  show (∏ j, (Cd.e j : K)) ∈ (Submodule.span R {(Cd.e i : K)} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨_, hrest⟩, by rw [hprod, mul_comm]; rfl⟩

private theorem mem_spanIn_one {R : Subalgebra k K} {f : K} (hf : f ∈ R) :
    f ∈ _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  have h := Submodule.smul_mem (Submodule.span R {(1 : K)}) (⟨f, hf⟩ : R) (Submodule.mem_span_singleton_self (1 : K))
  have e : (⟨f, hf⟩ : R) • (1 : K) = f := by
    change f * 1 = f
    exact mul_one f
  rw [e] at h
  exact h

private theorem eq_spanIn_one_of_one_mem {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) (h1 : (1 : K) ∈ J R) : J R = _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  obtain ⟨hsub, hspan, -⟩ := F.coherent_ideals.at_pt (isOpenSubspace_self F.normal_variety hW) hJ hR
  apply Set.Subset.antisymm
  · intro f hf
    exact mem_spanIn_one F (hsub hf)
  · intro x hx
    rw [← hspan]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr h1) hx

private theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

private theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a ^ n) :=
  ⟨R.pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact R.pow_mem ha.2.2 n⟩

private theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ j ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (f j)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ j ∈ s, f j) :=
  Finset.prod_induction f (fun x => _root_.Desingularization.LogRegularModels.IsUnitIn R x)
    (fun _ _ ha hb => isUnitIn_mul F ha hb) ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩ h

private theorem le_of_closureIdeal_subset {R ξ η : Subalgebra k K}
    (hξ : ξ ∈ _root_.Desingularization.LogRegularModels.spec R) (hη : η ∈ _root_.Desingularization.LogRegularModels.spec R)
    (h : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R ⊆
      Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R) : ξ ≤ η := by
  obtain ⟨-, hRξ, hlocξ⟩ := F.subalgebra_spectrum.spec_iff.mp hξ
  obtain ⟨-, hRη, -⟩ := F.subalgebra_spectrum.spec_iff.mp hη
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocξ x hx
  have hbη : _root_.Desingularization.LogRegularModels.IsUnitIn η b := by
    by_contra hnu
    have hbc : b ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R :=
      (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRη).mpr
        ⟨hb, hRη hb, hnu⟩
    have := ((Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ).mp (h hbc)).2
    exact this.2 hbu
  rw [div_eq_mul_inv]
  exact η.mul_mem (hRη ha) hbη.2.2

private theorem nonUnits_subset_spanIn_of_closureIdeal {R ξ : Subalgebra k K} {g : K}
    (hξ : ξ ∈ _root_.Desingularization.LogRegularModels.spec R)
    (hcl : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    _root_.Desingularization.LogRegularModels.nonUnits ξ ⊆ _root_.Desingularization.LogRegularModels.spanIn ξ {g} := by
  obtain ⟨-, hRξ, hloc⟩ := F.subalgebra_spectrum.spec_iff.mp hξ
  rintro y ⟨hy, hynu⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc y hy
  have hacl : a ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R := by
    refine (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ).mpr
      ⟨ha, hRξ ha, fun hau => hynu ?_⟩
    rw [div_eq_mul_inv]
    exact isUnitIn_mul F hau ⟨hbu.2.2, inv_ne_zero hbu.2.1, by rw [inv_inv]; exact hbu.1⟩
  rw [hcl] at hacl
  have hacl' : a ∈ Submodule.span R {g} := hacl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hacl'
  have hc' : (c : K) * g = a := hc
  show a / b ∈ (Submodule.span ξ {g} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨⟨(c : K) * b⁻¹, ξ.mul_mem (hRξ c.2) hbu.2.2⟩, ?_⟩
  change (c : K) * b⁻¹ * g = a / b
  rw [← hc', div_eq_mul_inv]
  ring

private theorem nonUnits_subset_spanIn_of_closureIdeal_set {R ξ : Subalgebra k K} {S : Set K}
    (hξ : ξ ∈ _root_.Desingularization.LogRegularModels.spec R)
    (hcl : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R S) :
    _root_.Desingularization.LogRegularModels.nonUnits ξ ⊆ _root_.Desingularization.LogRegularModels.spanIn ξ S := by
  obtain ⟨-, hRξ, hloc⟩ := F.subalgebra_spectrum.spec_iff.mp hξ
  rintro y ⟨hy, hynu⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc y hy
  have hacl : a ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R := by
    refine (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ).mpr
      ⟨ha, hRξ ha, fun hau => hynu ?_⟩
    rw [div_eq_mul_inv]
    exact isUnitIn_mul F hau ⟨hbu.2.2, inv_ne_zero hbu.2.1, by rw [inv_inv]; exact hbu.1⟩
  rw [hcl] at hacl
  have hacl' : a ∈ _root_.Desingularization.LogRegularModels.spanIn ξ S := by
    rw [← spanIn_spanIn hRξ]; exact Submodule.subset_span hacl
  have h2 := Submodule.smul_mem (Submodule.span ξ S) (⟨b⁻¹, hbu.2.2⟩ : ξ) hacl'
  have e : (⟨b⁻¹, hbu.2.2⟩ : ξ) • a = a / b := by
    change b⁻¹ * a = a / b
    rw [div_eq_mul_inv, mul_comm]
  rw [e] at h2
  exact h2

theorem component_coordinate' {V : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hπ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V π) {R : Subalgebra k K}
    (hR : R ∈ V) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    (hξc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) (hRξ : R ≤ ξ) :
    ∃ i, Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e i : Kˣ) : K)} ∧ (∀ c, c ≠ i → _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e c : K)) ∧
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator π ξ (Cd.e i : K) := by
  have hpt := isPoint_of_mem F.normal_variety hXv hR
  have hξpt := isPoint_of_mem F.normal_variety hXv hξV
  have hEFT := isEssentiallyFiniteType_of_mem F.normal_variety hXv hR
  have hmem := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.coords_mem_and_nonunits_eq_and_radical_eq Cd hCd
  have hξsp : ξ ∈ _root_.Desingularization.LogRegularModels.spec R := (F.normal_variety.gen hXv hR).mpr ⟨hξV, hRξ⟩
  have hπξ := F.coherent_ideals.gen hXv hπ hR hξV hRξ
  have hπnu := MonomialGenerators.subset_nonUnits_of_isBoundaryComponent hξc
  have hξloc := isLocalSubalgebra_of_mem F.subalgebra_spectrum F.normal_variety hXv hξV
  obtain ⟨i, hi⟩ : ∃ i, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e i : K) := by
    by_contra hall
    have hu := isUnitIn_prod F Finset.univ (fun j => (Cd.e j : K)) (fun j _ => not_not.mp (not_exists.mp hall j))
    have hprad : (∏ j, (Cd.e j : K)) ∈ _root_.Desingularization.LogRegularModels.radical R (π R) := by
      rw [hmem.2.2.2.2]
      exact ⟨Subalgebra.prod_mem _ (fun j _ => (hmem.1 j).1), 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩
    obtain ⟨-, n, hn⟩ := hprad
    have hnξ : (∏ j, (Cd.e j : K)) ^ n ∈ π ξ := by
      rw [hπξ, ← spanIn_spanIn hRξ]
      exact Submodule.subset_span hn
    exact (hπnu hnξ).2 (isUnitIn_pow F hu n)
  obtain ⟨ξi, hξisp, hcl, hunits, -⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.exists_face_mem_spec F.snc_log_coordinates Cd hEFT hCd {i}
  have hcl' : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξi R = _root_.Desingularization.LogRegularModels.spanIn R {(Cd.e i : K)} := by
    rw [hcl, Finset.coe_singleton, Set.image_singleton]
  have hRξi : R ≤ ξi := (F.subalgebra_spectrum.spec_iff.mp hξisp).2.1
  have hsub : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξi R ⊆
      Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R := by
    rw [hcl']
    intro x hx
    have hxR : x ∈ R := spanIn_subset (Set.singleton_subset_iff.mpr (hmem.1 i).1) hx
    refine (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ).mpr ⟨hxR, ?_⟩
    rw [← F.subalgebra_spectrum.nonU_add hξloc]
    have hx' : x ∈ _root_.Desingularization.LogRegularModels.spanIn ξ (_root_.Desingularization.LogRegularModels.spanIn R {(Cd.e i : K)}) :=
      Submodule.subset_span hx
    rw [spanIn_spanIn hRξ] at hx'
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (show (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ from ⟨hRξ (hmem.1 i).1, hi⟩)) hx'
  have hle : ξ ≤ ξi := le_of_closureIdeal_subset F hξsp hξisp hsub
  have hξi_sp : ξi ∈ _root_.Desingularization.LogRegularModels.spec ξ := F.subalgebra_spectrum.mid hξisp hRξ hle
  have hinu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξi (Cd.e i : K) := by
    have h1 : (Cd.e i : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξi R := by
      rw [hcl']; exact Submodule.mem_span_singleton_self _
    exact ((Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξi).mp h1).2.2
  have hdvr := MonomialGenerators.isDiscreteValuationRing_of_isBoundaryComponent F.subalgebra_spectrum F.krull hξpt hξc
  have heq : ξi = ξ := (F.krull.minimal hpt (hmem.1 i).1 (Units.ne_zero _) hξsp hi).mp hdvr ξi hξi_sp hinu
  subst heq
  have hnuξ := nonUnits_subset_spanIn_of_closureIdeal F hξsp hcl'
  have heiξ : (Cd.e i : K) ∈ ξi := hRξ (hmem.1 i).1
  have hemono : (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.monomials π ξi := by
    refine ⟨heiξ, Units.ne_zero _, ?_⟩
    intro f hf
    have hfn := hπnu hf
    exact ⟨hfn.1, 1, by rw [pow_one]; exact hnuξ hfn⟩
  refine ⟨i, hcl', fun c hc => hunits c (by simpa using hc), hemono, hi, ?_⟩
  obtain ⟨g, hg⟩ := MonomialGenerators.exists_isMonomialGenerator_of_isBoundaryComponent hξc
  obtain ⟨n0, hn0⟩ := hg.2.2 _ hemono
  have hgsp := hnuξ (MonomialGenerators.generator_mem_nonUnits hg)
  have hgsp' : g ∈ Submodule.span ξi {(Cd.e i : K)} := hgsp
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hgsp'
  have ha' : (a : K) * (Cd.e i : K) = g := ha
  have hg0 : g ≠ 0 := MonomialGenerators.isMonomialGenerator_ne_zero hg
  have hane : (a : K) ≠ 0 := by
    rintro h; rw [h, zero_mul] at ha'; exact hg0 ha'.symm
  have hn01 : n0 = 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : n0 = 0 := by omega
      subst h0
      exact hi (by simpa using hn0)
    · obtain ⟨n, rfl⟩ : ∃ n, n0 = n + 2 := ⟨n0 - 2, by omega⟩
      apply hi
      refine ⟨heiξ, Units.ne_zero _, ?_⟩
      have hei0 : (Cd.e i : K) ≠ 0 := Units.ne_zero _
      have key : ((Cd.e i : K))⁻¹ = ((Cd.e i : K) / g ^ (n + 2)) * (a : K) ^ (n + 2) * (Cd.e i : K) ^ n := by
        rw [← ha']
        field_simp
        ring
      rw [key]
      exact ξi.mul_mem (ξi.mul_mem hn0.1 (ξi.pow_mem a.2 _)) (ξi.pow_mem heiξ _)
  subst hn01
  have hu1 : _root_.Desingularization.LogRegularModels.IsUnitIn ξi ((Cd.e i : K) / g) := by simpa using hn0
  have hu2 : _root_.Desingularization.LogRegularModels.IsUnitIn ξi (g / (Cd.e i : K)) := by
    have h3 : _root_.Desingularization.LogRegularModels.IsUnitIn ξi ((Cd.e i : K) / g)⁻¹ :=
      ⟨hu1.2.2, inv_ne_zero hu1.2.1, by rw [inv_inv]; exact hu1.1⟩
    rwa [inv_div] at h3
  intro m hm
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  refine ⟨n, ?_⟩
  have h4 := isUnitIn_mul F hn (isUnitIn_pow F hu2 n)
  have hei0 : (Cd.e i : K) ≠ 0 := Units.ne_zero _
  convert h4 using 1
  rw [div_pow]
  field_simp

theorem eq_of_dominates_of_one_mem (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) {V : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V J)
    {R' R : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V J) (hR : R ∈ V) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) (h1 : (1 : K) ∈ J R) :
    R' = R := by
  have hR1 := eq_spanIn_one_of_one_mem F hV hJ hR h1
  have hRnb : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V J :=
    (hN.of_princ hV hJ hR).mpr ⟨1, hR1⟩
  have hnb := (hN.var hV hJ).1
  exact F.normal_variety.dom_eq hnb hR' hRnb
    (isLocalSubalgebra_of_mem F.subalgebra_spectrum F.normal_variety hnb hR') ⟨le_rfl, subset_rfl⟩ hd

theorem mem_of_mem_normalizedBlowup_of_one_mem (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) {V : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V J)
    {R R'' : Subalgebra k K} (hR : R ∈ V) (h1 : (1 : K) ∈ J R) (hR'' : R'' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V J) (hle : R ≤ R'') :
    R'' ∈ V ∧ (1 : K) ∈ J R'' := by
  have hR1 := eq_spanIn_one_of_one_mem F hV hJ hR h1
  have hRnb : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V J :=
    (hN.of_princ hV hJ hR).mpr ⟨1, hR1⟩
  have hnb := (hN.var hV hJ).1
  have hsp : R'' ∈ _root_.Desingularization.LogRegularModels.spec R := (F.normal_variety.gen hnb hRnb).mpr ⟨hR'', hle⟩
  have hR''V : R'' ∈ V := ((F.normal_variety.gen hV hR).mp hsp).1
  refine ⟨hR''V, ?_⟩
  rw [F.coherent_ideals.gen hV hJ hR hR''V hle]
  exact Submodule.subset_span h1

theorem components_normalizedBlowup_of_one_mem (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) {V : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V J) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1 : K) ∈ J R) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V J) π R = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π R := by
  ext ξ
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1', h2, h3⟩
    exact ⟨(mem_of_mem_normalizedBlowup_of_one_mem F hN hV hJ hR h1 h1' h2).1, h2, h3⟩
  · rintro ⟨h1', h2, h3⟩
    refine ⟨?_, h2, h3⟩
    have hξ1 : (1 : K) ∈ J ξ := by
      rw [F.coherent_ideals.gen hV hJ hR h1' h2]
      exact Submodule.subset_span h1
    exact (hN.of_princ hV hJ h1').mpr ⟨1, eq_spanIn_one_of_one_mem F hV hJ h1' hξ1⟩

theorem mem_of_le_of_mem {W W' : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hW' : _root_.Desingularization.LogRegularModels.IsNormalVariety W') {R ξ : Subalgebra k K} (hRW : R ∈ W)
    (hRW' : R ∈ W') (hξ : ξ ∈ W') (hle : R ≤ ξ) : ξ ∈ W := by
  have hsp : ξ ∈ _root_.Desingularization.LogRegularModels.spec R := (F.normal_variety.gen hW' hRW').mpr ⟨hξ, hle⟩
  exact ((F.normal_variety.gen hW hRW).mp hsp).1

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem face_at_point {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {R : Subalgebra k K}
    (hR : R ∈ V) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (A : Set (Subalgebra k K))
    (hA : A ⊆ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R) :
    ∃ Z ∈ V, R ≤ Z ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) Z ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) Z = A ∧
      ∃ T : Finset (Fin Cd.r), T.card = A.ncard ∧
        Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal Z R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))) ∧
        ∀ i, i ∉ T → _root_.Desingularization.LogRegularModels.IsUnitIn Z (Cd.e i : K) := by
  classical
  obtain ⟨hXv, hπ₀, hVv, hLO, hlr⟩ := id hG
  have hpbcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) :=
    (F.coherent_ideals.pull_idl hXv (isOpenSubspace_self F.normal_variety hVv) hLO hπ₀).1
  have hEFT := isEssentiallyFiniteType_of_mem F.normal_variety hVv hR
  have hcomp : ∀ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R,
      ∃ i, Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e i : Kˣ) : K)} ∧
        (∀ c, c ≠ i → _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e c : K)) ∧
        MonomialGenerators.IsMonomialGenerator (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ (Cd.e i : K) := by
    rintro ξ ⟨hξV, hRξ, hξc⟩
    exact component_coordinate' F hVv hpbcoh hR Cd hCd hξV hξc hRξ
  have hsp : ∀ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R,
      ξ ∈ _root_.Desingularization.LogRegularModels.spec R := by
    rintro ξ ⟨hξV, hRξ, -⟩
    exact (F.normal_variety.gen hVv hR).mpr ⟨hξV, hRξ⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin Cd.r), ∀ i, i ∈ T ↔ ∃ ξ ∈ A, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e i : K) :=
    ⟨Finset.univ.filter (fun i => ∃ ξ ∈ A, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e i : K)), fun i => by simp⟩
  obtain ⟨Z, hZsp, hZcl, hZu, -⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.exists_face_mem_spec F.snc_log_coordinates Cd hEFT hCd T
  have hRZ : R ≤ Z := (F.subalgebra_spectrum.spec_iff.mp hZsp).2.1
  have hZV : Z ∈ V := ((F.normal_variety.gen hVv hR).mp hZsp).1
  have hcompZ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) Z = A := by
    ext ξ
    constructor
    · rintro ⟨hξV, hZξ, hξc⟩
      have hξR : ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R :=
        ⟨hξV, le_trans hRZ hZξ, hξc⟩
      obtain ⟨i, hicl, -, hig⟩ := hcomp ξ hξR
      have hiT : i ∈ T := by
        by_contra hiT
        have hu := hZu i hiT
        exact hig.2.1 ⟨hZξ hu.1, hu.2.1, hZξ hu.2.2⟩
      obtain ⟨ξ', hξ'A, hξ'nu⟩ := (hT i).mp hiT
      obtain ⟨i', hi'cl, hi'u, -⟩ := hcomp ξ' (hA hξ'A)
      have hii' : i = i' := by
        by_contra hne
        exact hξ'nu (hi'u i hne)
      subst hii'
      have := eq_of_closureIdeal_eq F (hsp ξ hξR) (hsp ξ' (hA hξ'A)) (hicl.trans hi'cl.symm)
      rw [this]
      exact hξ'A
    · intro hξA
      obtain ⟨hξV, hRξ, hξc⟩ := hA hξA
      refine ⟨hξV, ?_, hξc⟩
      obtain ⟨i, hicl, -, hig⟩ := hcomp ξ (hA hξA)
      have hiT : i ∈ T := (hT i).mpr ⟨ξ, hξA, hig.2.1⟩
      apply le_of_closureIdeal_subset F hZsp (hsp ξ (hA hξA))
      rw [hicl, hZcl]
      intro x hx
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hiT))) hx
  have hstrat : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) Z := by
    refine ⟨hlr Z hZV, ?_⟩
    intro x hx
    have hnuZ := nonUnits_subset_spanIn_of_closureIdeal_set F hZsp hZcl hx
    refine ⟨hx.1, 1, ?_⟩
    rw [pow_one]
    refine Submodule.span_mono ?_ hnuZ
    rintro _ ⟨i, hiT, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 : (Cd.e i : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal Z R := by
        rw [hZcl]; exact Submodule.subset_span (Set.mem_image_of_mem _ hiT)
      exact ((Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRZ).mp h1).2
    · exact MonomialGenerators.mem_monomials_of_le F.coherent_ideals hVv hpbcoh hR hZV hRZ
        (coordinate_mem_monomials F hVv hpbcoh hR Cd hCd i)
  have hcard : T.card = A.ncard := by
    rw [← Set.ncard_coe_finset]
    symm
    refine Set.ncard_congr (fun ξ hξ => (hcomp ξ (hA hξ)).choose) ?_ ?_ ?_
    · intro ξ hξ
      exact Finset.mem_coe.mpr ((hT _).mpr ⟨ξ, hξ, (hcomp ξ (hA hξ)).choose_spec.2.2.2.1⟩)
    · intro ξ ξ' hξ hξ' heq
      have h1 := (hcomp ξ (hA hξ)).choose_spec.1
      have h2 := (hcomp ξ' (hA hξ')).choose_spec.1
      rw [heq] at h1
      exact eq_of_closureIdeal_eq F (hsp ξ (hA hξ)) (hsp ξ' (hA hξ')) (h1.trans h2.symm)
    · intro i hi
      obtain ⟨ξ, hξA, hξnu⟩ := (hT i).mp (Finset.mem_coe.mp hi)
      refine ⟨ξ, hξA, ?_⟩
      by_contra hne
      exact hξnu ((hcomp ξ (hA hξA)).choose_spec.2.1 i (Ne.symm hne))
  exact ⟨Z, hZV, hRZ, hstrat, hcompZ, T, hcard, hZcl, fun i hi => hZu i hi⟩

theorem components_of_component {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {ξ : Subalgebra k K} (hξV : ξ ∈ V) (hξc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ = {ξ} := by
  obtain ⟨-, -, hVv, -, -⟩ := id hG
  ext ξ'
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hξ'V, hle, hbd⟩
    obtain ⟨g, hg⟩ := MonomialGenerators.exists_isMonomialGenerator_of_isBoundaryComponent hξc
    have hsp : ξ' ∈ _root_.Desingularization.LogRegularModels.spec ξ := (F.normal_variety.gen hVv hξV).mpr ⟨hξ'V, hle⟩
    refine MonomialGenerators.eq_of_mem_spec_of_not_isUnit_generator F.subalgebra_spectrum
      (isLocalSubalgebra_of_mem F.subalgebra_spectrum F.normal_variety hVv hξV) hξc hg hsp ?_
    intro hu
    obtain ⟨g', hg', hg'nu, -⟩ := hbd.2
    obtain ⟨m, hm, hdiv⟩ := (F.local_toric_structure.gen K X π₀ V hG ξ hξV ξ' hξ'V hle).2 g' hg'
    have hmu := MonomialGenerators.isUnit_monomial_of_le_of_isUnit_generator hg hm hle hu
    apply hg'nu
    have := isUnitIn_mul F hdiv hmu
    rwa [div_mul_cancel₀ _ hmu.2.1] at this
  · rintro rfl
    exact ⟨hξV, le_rfl, hξc⟩

theorem stratum_eq_top_of_components_empty {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {ρ : Subalgebra k K}
    (hρV : ρ ∈ V) (hρ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) (h0 : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ = ∅) : ρ = ⊤ := by
  obtain ⟨hXv, hπ₀, hVv, -, -⟩ := id hG
  have hpt := isPoint_of_mem F.normal_variety hVv hρV
  have hsff := (F.subalgebra_spectrum.pt hpt).2.2.1
  
  have hpbρ : _root_.Desingularization.LogRegularModels.pullback X π₀ ρ ⊆ (ρ : Set K) := by
    apply spanIn_subset
    rintro f ⟨R, hRX, hdom, hf⟩
    exact hdom.1 ((F.coherent_ideals.at_pt (isOpenSubspace_self F.normal_variety hXv) hπ₀ hRX).1 hf)
  have h1mono : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ := by
    refine ⟨ρ.one_mem, one_ne_zero, ?_⟩
    intro f hf
    refine ⟨hpbρ hf, 1, ?_⟩
    rw [pow_one]
    exact mem_spanIn_one F (hpbρ hf)
  
  have hunit : ∀ x ∈ ρ, x ≠ 0 → _root_.Desingularization.LogRegularModels.IsUnitIn ρ x := by
    intro x hx hx0
    by_contra hxu
    have hxn : x ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ := ⟨hx, hxu⟩
    obtain ⟨-, n, hn⟩ := hρ.2 hxn
    by_cases hS : (_root_.Desingularization.LogRegularModels.nonUnits ρ ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) = ∅
    · have hn' : x ^ n ∈ (Submodule.span ρ (∅ : Set K) : Set K) := by
        have := hn; unfold _root_.Desingularization.LogRegularModels.spanIn at this; rwa [hS] at this
      rw [Submodule.span_empty, Submodule.bot_coe, Set.mem_singleton_iff] at hn'
      exact hx0 (pow_eq_zero_iff'.mp hn').1
    · obtain ⟨m, hmn, hm⟩ := Set.nonempty_iff_ne_empty.mpr hS
      have hdiv := (F.local_toric_structure.div K X π₀ V hG ρ hρV m hm 1 h1mono).mpr (by
        intro ξ hξ; rw [h0] at hξ; exact absurd hξ (Set.notMem_empty ξ))
      exact hmn.2 ⟨hmn.1, hm.2.1, by rwa [one_div] at hdiv⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hsff y
  rw [div_eq_mul_inv]
  exact ρ.mul_mem ha (hunit b hb hb0).2.2

end
end Desingularization.WeakFactorization.BarycentricBlowups
