import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ComapBaseDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace FractionSubalgebraValuation
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_of_isUnitIn_mul {O : Subalgebra k K} {x y : K} (hx : x ∈ O) (hy : y ∈ O) (h : IsUnitIn O (x * y)) : IsUnitIn O x := by
  obtain ⟨-, h0, hinv⟩ := h
  refine ⟨hx, left_ne_zero_of_mul h0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
    field_simp
  rw [this]; exact mul_mem hy hinv

theorem isUnitIn_mul {O : Subalgebra k K} {x y : K} (hx : IsUnitIn O x) (hy : IsUnitIn O y) : IsUnitIn O (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (O : Subalgebra k K) : IsUnitIn O 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

open Classical in
noncomputable def trivialPoint (hB : ChartAxioms k) (O : Subalgebra k K) (hO : IsLocalSubalgebra O) : LocalSeminorm k K where
  R := O
  v x := if IsUnitIn O x then 1 else 0
  junk x hx := by rw [if_neg (fun h => hx h.1)]
  nonneg x := by split_ifs <;> norm_num
  one := by rw [if_pos (isUnitIn_one O)]
  mul x hx y hy := by
    by_cases h : IsUnitIn O (x * y)
    · rw [if_pos h, if_pos (isUnitIn_of_isUnitIn_mul hx hy h), if_pos (isUnitIn_of_isUnitIn_mul hy hx (by rw [mul_comm]; exact h))]; norm_num
    · rw [if_neg h]
      by_cases h1 : IsUnitIn O x
      · by_cases h2 : IsUnitIn O y
        · exact absurd (isUnitIn_mul h1 h2) h
        · rw [if_neg h2]; norm_num
      · rw [if_neg h1]; norm_num
  add x hx y hy := by
    by_cases h : IsUnitIn O (x + y)
    · rw [if_pos h]
      by_cases h1 : IsUnitIn O x
      · rw [if_pos h1]; split_ifs <;> norm_num
      · by_cases h2 : IsUnitIn O y
        · rw [if_pos h2]; split_ifs <;> norm_num
        · exfalso
          have hs := hB.nonU_add hO
          have hxy : x + y ∈ spanIn O (nonUnitsIn O) :=
            add_mem (Submodule.subset_span ⟨hx, h1⟩) (Submodule.subset_span ⟨hy, h2⟩)
          rw [hs] at hxy
          exact hxy.2 h
    · rw [if_neg h]; split_ifs <;> norm_num
  triv c := by split_ifs <;> norm_num
  supp x hx := by split_ifs with h <;> simp [h]

theorem isLocalSubalgebra_point (w : LocalSeminorm k K) : IsLocalSubalgebra w.R := by
  intro x hx
  by_cases h : IsUnitIn w.R x
  · exact Or.inl h
  · right
    have h0 : w.v x = 0 := (w.supp x hx).2 h
    have h1x : (1 : K) - x ∈ w.R := sub_mem (one_mem _) hx
    have hle := w.add (1 - x) h1x x hx
    rw [sub_add_cancel, w.one, h0] at hle
    have hpos : w.v (1 - x) ≠ 0 := by
      intro h'; rw [h'] at hle; norm_num at hle
    by_contra hn
    exact hpos ((w.supp _ h1x).2 hn)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']

theorem exists_isValuationSubalgebra_extension_isUnit (hB : ChartAxioms k) {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {u : K'} (hu : Transcendental K u) :
    ∃ O' : Subalgebra k K', IsValuationSubalgebra O' ∧ comapBase (K := K) O' = O ∧ u ∈ O' ∧ u⁻¹ ∈ O' := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  have hOl : IsLocalSubalgebra O := (hB.val hO).1
  let w : LocalSeminorm k K := trivialPoint hB O hOl
  haveI : IsLocalRing w.R := hB.loc_iff.1 hOl
  have h1 : (0 : ℝ) < 1 := one_pos
  let w' := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.gaussPoint w u hu h1
  have hres : w'.RestrictsTo w := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.gaussPoint_restrictsTo
  have hloc : IsLocalSubalgebra w'.R := isLocalSubalgebra_point w'
  obtain ⟨O', hO', hdom⟩ := hB.val_ex hloc
  have huS : u ∈ w'.R := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.T_mem_gaussPointRing (hT := hu) (hρ := h1)
  have huS' : u⁻¹ ∈ w'.R := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.T_inv_mem_gaussPointRing (hT := hu) (hρ := h1)
  refine ⟨O', hO', ?_, hdom.1 huS, hdom.1 huS'⟩
  ext a
  constructor
  · intro ha
    by_contra hnot
    have hinv : a⁻¹ ∈ O := (hO a).resolve_left hnot
    have ha0 : a ≠ 0 := by rintro rfl; exact hnot (zero_mem _)
    have hnu : ¬ IsUnitIn O a⁻¹ := fun h => hnot (by simpa using h.2.2)
    have hv0 : w.v a⁻¹ = 0 := (w.supp _ hinv).2 hnu
    have hS : algebraMap K K' a⁻¹ ∈ w'.R := by
      have := hres.1; rw [SetLike.ext_iff] at this; exact (this a⁻¹).1 hinv
    have hv0' : w'.v (algebraMap K K' a⁻¹) = 0 := by rw [← hres.2]; exact hv0
    have hnS : ¬ IsUnitIn w'.R (algebraMap K K' a⁻¹) := (w'.supp _ hS).1 hv0'
    have hnO' := (hdom.2 ⟨hS, hnS⟩).2
    apply hnO'
    refine ⟨hdom.1 hS, by simpa using ha0, ?_⟩
    rw [← map_inv₀, inv_inv]; exact ha
  · intro ha
    have hS : algebraMap K K' a ∈ w'.R := by
      have := hres.1; rw [SetLike.ext_iff] at this; exact (this a).1 ha
    exact hdom.1 hS
end
end FractionSubalgebraValuation
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
