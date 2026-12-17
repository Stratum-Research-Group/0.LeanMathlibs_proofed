import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.DominationByValuationRing
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace AffineCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem genericPoint_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

noncomputable def sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) h).hom

theorem stalkToField_germ (U : S.Opens) (x : S) (hx : x ∈ U) (a : Γ(S, U)) :
    stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U (genericPoint_mem hx) a := by
  simp only [stalkToField, sectionsToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ x U hx a)

theorem sectionsToField_injective (U : S.Opens) (h : genericPoint S ∈ U) : Function.Injective (sectionsToField M U h) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ h)

theorem algebraMap_mem_range_sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : algebraMap k K c ∈ (sectionsToField M U h).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom
    (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [sectionsToField, RingHom.comp_apply]
  rw [TopCat.Presheaf.germ_res_apply]

noncomputable def chartSubalgebra (U : S.Opens) (h : genericPoint S ∈ U) : Subalgebra k K :=
  { (sectionsToField M U h).range with algebraMap_mem' := algebraMap_mem_range_sectionsToField M U h }

theorem mem_chartSubalgebra {U : S.Opens} {h : genericPoint S ∈ U} {z : K} : z ∈ chartSubalgebra M U h ↔ ∃ a, sectionsToField M U h a = z := Iff.rfl

theorem mem_stalkSubalgebra {x : S} {z : K} : z ∈ M.stalkSubalgebra x ↔ ∃ t, stalkToField M x t = z := by
  rw [stalkSubalgebra_eq_stalkImage]; exact Iff.rfl

theorem isUnit_stalkToField_iff (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (x : S) (t : S.presheaf.stalk x) :
    Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (stalkToField M x t) ↔ IsUnit t := by
  have h1 := hB.isU_iff (R := M.stalkSubalgebra x) (stalkEquivStalkSubalgebra M x t)
  have h2 : ((stalkEquivStalkSubalgebra M x t : M.stalkSubalgebra x) : K) = stalkToField M x t := rfl
  rw [h2] at h1
  rw [h1]
  exact isUnit_map_iff (stalkEquivStalkSubalgebra M x) t

instance instIsLocalRingStalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  (stalkEquivStalkSubalgebra M x).isLocalRing

theorem chartSubalgebra_le_stalkSubalgebra (U : S.Opens) (x : S) (hx : x ∈ U) : chartSubalgebra M U (genericPoint_mem hx) ≤ M.stalkSubalgebra x := by
  intro z hz
  obtain ⟨a, rfl⟩ := (mem_chartSubalgebra M).1 hz
  exact (mem_stalkSubalgebra M).2 ⟨_, stalkToField_germ M U x hx a⟩

theorem stalkSubalgebra_mem_spec_of_isLocalization_atPrime (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (U : S.Opens) (x : S) (hx : x ∈ U) (P : Ideal Γ(S, U)) [P.IsPrime]
    (hL : @IsLocalization.AtPrime _ _ (S.presheaf.stalk x) _
      (S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩) P _) :
    M.stalkSubalgebra x ∈ Desingularization.LogRegularModels.spec (chartSubalgebra M U (genericPoint_mem hx)) ∧ ∀ a, Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (sectionsToField M U (genericPoint_mem hx) a) ↔ a ∉ P := by
  let _ := S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩
  have hU : ∀ a, Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (sectionsToField M U (genericPoint_mem hx) a) ↔ a ∉ P := by
    intro a
    rw [← stalkToField_germ M U x hx a, isUnit_stalkToField_iff M hB]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (S := S.presheaf.stalk x) P a)
  refine ⟨hB.spec_iff.2 ⟨hB.loc_iff.2 inferInstance, chartSubalgebra_le_stalkSubalgebra M U x hx, ?_⟩, hU⟩
  intro z hz
  obtain ⟨t, rfl⟩ := (mem_stalkSubalgebra M).1 hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl t
  have hsU := (hU s).2 s.2
  refine ⟨sectionsToField M U (genericPoint_mem hx) a, (mem_chartSubalgebra M).2 ⟨a, rfl⟩, sectionsToField M U (genericPoint_mem hx) s, (mem_chartSubalgebra M).2 ⟨s, rfl⟩, hsU, ?_⟩
  have hne : sectionsToField M U (genericPoint_mem hx) s ≠ 0 := hsU.2.1
  rw [eq_div_iff hne, ← hs, ← stalkToField_germ, ← stalkToField_germ, ← map_mul]
  congr 1
  exact IsLocalization.mk'_spec _ a s
end AffineCharts
end Desingularization.SemistableReduction.SchemeModels
