import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace VarietyCharts

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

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

noncomputable def chartOfOpen (U : S.Opens) (h : genericPoint S ∈ U) : Subalgebra k K :=
  { (sectionsToField M U h).range with algebraMap_mem' := algebraMap_mem_range_sectionsToField M U h }

theorem mem_chartOfOpen_iff {U : S.Opens} {h : genericPoint S ∈ U} {z : K} : z ∈ chartOfOpen M U h ↔ ∃ a, sectionsToField M U h a = z := Iff.rfl

theorem mem_point_iff {x : S} {z : K} : z ∈ M.point x ↔ ∃ t, stalkToField M x t = z := by
  rw [point_eq_stalkImage]; exact Iff.rfl

theorem isUnitIn_point_stalkToField_iff (x : S) (t : S.presheaf.stalk x) :
    IsUnitIn (M.point x) (stalkToField M x t) ↔ IsUnit t := by
  have h1 := NormalAffineChart.isUnitIn_coe_iff (R := M.point x) (stalkEquivImage M x t)
  have h2 : ((stalkEquivImage M x t : M.point x) : K) = stalkToField M x t := rfl
  rw [h2] at h1
  rw [h1]
  exact isUnit_map_iff (stalkEquivImage M x) t

instance instIsLocalRingPoint (x : S) : IsLocalRing (M.point x) :=
  (stalkEquivImage M x).isLocalRing

theorem chartOfOpen_le_point (U : S.Opens) (x : S) (hx : x ∈ U) : chartOfOpen M U (genericPoint_mem hx) ≤ M.point x := by
  intro z hz
  obtain ⟨a, rfl⟩ := (mem_chartOfOpen_iff M).1 hz
  exact (mem_point_iff M).2 ⟨_, stalkToField_germ M U x hx a⟩

theorem point_mem_spec_and_isUnitIn_iff (U : S.Opens) (x : S) (hx : x ∈ U) (P : Ideal Γ(S, U)) [P.IsPrime]
    (hL : @IsLocalization.AtPrime _ _ (S.presheaf.stalk x) _
      (S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩) P _) :
    M.point x ∈ spec (chartOfOpen M U (genericPoint_mem hx)) ∧ ∀ a, IsUnitIn (M.point x) (sectionsToField M U (genericPoint_mem hx) a) ↔ a ∉ P := by
  let _ := S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩
  have hU : ∀ a, IsUnitIn (M.point x) (sectionsToField M U (genericPoint_mem hx) a) ↔ a ∉ P := by
    intro a
    rw [← stalkToField_germ M U x hx a, isUnitIn_point_stalkToField_iff M]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (S := S.presheaf.stalk x) P a)
  refine ⟨NormalAffineChart.mem_spec_iff.2 ⟨NormalAffineChart.isLocalSubalgebra_iff.2 inferInstance, chartOfOpen_le_point M U x hx, ?_⟩, hU⟩
  intro z hz
  obtain ⟨t, rfl⟩ := (mem_point_iff M).1 hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl t
  have hsU := (hU s).2 s.2
  refine ⟨sectionsToField M U (genericPoint_mem hx) a, (mem_chartOfOpen_iff M).2 ⟨a, rfl⟩, sectionsToField M U (genericPoint_mem hx) s, (mem_chartOfOpen_iff M).2 ⟨s, rfl⟩, hsU, ?_⟩
  have hne : sectionsToField M U (genericPoint_mem hx) s ≠ 0 := hsU.2.1
  rw [eq_div_iff hne, ← hs, ← stalkToField_germ, ← stalkToField_germ, ← map_mul]
  congr 1
  exact IsLocalization.mk'_spec _ a s

theorem point_mem_spec_chartOfOpen {U : S.Opens} (hU : IsAffineOpen U) (x : S) (hx : x ∈ U) :
    M.point x ∈ spec (chartOfOpen M U (genericPoint_mem hx)) :=
  (point_mem_spec_and_isUnitIn_iff M U x hx (hU.primeIdealOf ⟨x, hx⟩).asIdeal (hU.isLocalization_stalk ⟨x, hx⟩)).1

noncomputable def sectionsToChart (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* chartOfOpen M U h :=
  (sectionsToField M U h).codRestrict (chartOfOpen M U h) (fun a => (mem_chartOfOpen_iff M).2 ⟨a, rfl⟩)

theorem exists_mem_eq_point_of_mem_spec {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U)
    (R : Subalgebra k K) (hR : R ∈ spec (chartOfOpen M U h)) : ∃ x, x ∈ U ∧ R = M.point x := by
  obtain ⟨p, hp, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨p.comap (sectionsToChart M U h), Ideal.comap_isPrime _ _⟩
  have hy : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  obtain ⟨hmem, hiff⟩ := point_mem_spec_and_isUnitIn_iff M U (hU.fromSpec y) hy y.asIdeal (hU.isLocalization_stalk' y hy)
  refine ⟨hU.fromSpec y, hy, ?_⟩
  have hle : chartOfOpen M U h ≤ M.point (hU.fromSpec y) := chartOfOpen_le_point M U _ hy
  obtain ⟨p', hp', hiff', heq, -⟩ := NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec hle hmem
  rw [heq]
  congr 1
  ext a
  obtain ⟨b, rfl⟩ : ∃ b, sectionsToChart M U h b = a := by
    obtain ⟨b, hb⟩ := (mem_chartOfOpen_iff M).1 a.2
    exact ⟨b, Subtype.ext hb⟩
  rw [hiff']
  have := hiff b
  change _ ↔ ¬ IsUnitIn _ (sectionsToField M U h b)
  rw [this, not_not]
  exact Iff.rfl

theorem isFractionField_chartOfOpen {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : IsFractionField (chartOfOpen M U h) := by
  have : Nonempty U := ⟨⟨_, h⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  intro z
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := Γ(S, U)) w
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨sectionsToField M U h a, (mem_chartOfOpen_iff M).2 ⟨a, rfl⟩, sectionsToField M U h b, (mem_chartOfOpen_iff M).2 ⟨b, rfl⟩,
    fun h0 => hb0 (sectionsToField_injective M U h (h0.trans (map_zero _).symm)), ?_⟩
  rw [← e, map_div₀]
  rfl

end VarietyCharts
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
