import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryStratumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LexGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

def idealSet {A : Subalgebra Λ K} (P : Ideal A) : Set K := {x | ∃ a ∈ P, (a : K) = x}

theorem mem_spanIn_singleton_iff {R : Subalgebra Λ K} {m z : K} : z ∈ spanIn R {m} ↔ ∃ r ∈ R, z = r * m := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mul_mem_spanIn {R : Subalgebra Λ K} {S : Set K} {a y : K} (ha : a ∈ R) (hy : y ∈ spanIn R S) :
    a * y ∈ spanIn R S := Submodule.smul_mem _ (⟨a, ha⟩ : R) hy

theorem mem_spanIn_of_mem {R : Subalgebra Λ K} {S : Set K} {y : K} (hy : y ∈ S) : y ∈ spanIn R S :=
  Submodule.subset_span hy

theorem spanIn_subset {R : Subalgebra Λ K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact mul_mem a.2 hx

theorem spanIn_subset_spanIn {R : Subalgebra Λ K} {S T : Set K} (h : S ⊆ spanIn R T) :
    spanIn R S ⊆ spanIn R T := by
  unfold spanIn
  exact Submodule.span_le.2 h

theorem spanIn_spanIn {R E : Subalgebra Λ K} (h : R ≤ E) (T : Set K) :
    spanIn E (spanIn R T) = spanIn E T := by
  apply le_antisymm
  · exact spanIn_subset_spanIn (AwayLocalization.spanIn_mono h T)
  · exact spanIn_subset_spanIn (fun x hx => mem_spanIn_of_mem (mem_spanIn_of_mem hx))

theorem localizationAt_le_localizationAt_iff {A : Subalgebra Λ K} {p P : Ideal A} (hp : p.IsPrime) (hP : P.IsPrime) :
    localizationAt A p ≤ localizationAt A P ↔ P ≤ p := by
  constructor
  · intro h a ha
    by_contra hap
    exact (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP a).1 ha (NormalAffineChart.IsUnitIn.mono h (isUnitIn_localizationAt hap))
  · intro h x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hp).1 hx
    exact (mem_localizationAt hP).2 ⟨a, b, fun hb' => hb (h hb'), rfl⟩

theorem mem_spanIn_idealSet_iff {A : Subalgebra Λ K} (P : Ideal A) {x : K} :
    x ∈ spanIn A (idealSet P) ↔ x ∈ idealSet P := by
  constructor
  · intro hx
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, P.zero_mem, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, P.add_mem ha hb, rfl⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨c * a, P.mul_mem_left c ha, rfl⟩
  · exact fun hx => mem_spanIn_of_mem hx

theorem idealSet_subset {A : Subalgebra Λ K} (P : Ideal A) : idealSet P ⊆ (A : Set K) := by
  rintro _ ⟨a, _, rfl⟩
  exact a.2

theorem mem_of_mem_spanIn_of_isLocalizationOf {A R : Subalgebra Λ K} (hAR : IsLocalizationOf A R) {P : Ideal A} (hP : P.IsPrime)
    (hU : ∀ s : A, IsUnitIn R s → s ∉ P) {a : A} (ha : (a : K) ∈ spanIn R (idealSet P)) : a ∈ P := by
  obtain ⟨b, hbA, hbU, hb⟩ := (NormalAffineChart.mem_span_iff_of_isLocalizationOf hAR).1 ha
  obtain ⟨c, hc, hce⟩ := (mem_spanIn_idealSet_iff P).1 hb
  have hc' : c = ⟨b, hbA⟩ * a := Subtype.ext hce
  rw [hc'] at hc
  exact (hP.mem_or_mem hc).resolve_left (hU ⟨b, hbA⟩ hbU)

theorem mem_of_mem_spanIn_localizationAt_idealSet {A : Subalgebra Λ K} {p P : Ideal A} (hp : p.IsPrime) (hP : P.IsPrime) (hPp : P ≤ p)
    {a : A} (ha : (a : K) ∈ spanIn (localizationAt A p) (idealSet P)) : a ∈ P :=
  mem_of_mem_spanIn_of_isLocalizationOf (NormalAffineChart.isLocalizationOf_localizationAt hp) hP (fun s hs hsP => (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp s).1 (hPp hsP) hs) ha

theorem nonUnitsIn_localizationAt {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) :
    nonUnitsIn (localizationAt A P) = spanIn (localizationAt A P) (idealSet P) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hnu⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hP).1 hx
    by_cases ha : a ∈ P
    · rw [div_eq_inv_mul]
      exact mul_mem_spanIn (isUnitIn_localizationAt hb).2.2 (mem_spanIn_of_mem ⟨a, ha, rfl⟩)
    · exact absurd (NormalAffineChart.isUnitIn_localizationAt_div hP ha hb) hnu
  · rw [← NormalAffineChart.spanIn_nonUnitsIn_eq (NormalAffineChart.isLocalSubalgebra_localizationAt hP)]
    apply Submodule.span_mono
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨le_localizationAt A P a.2, (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP a).1 ha⟩

theorem localizationAt_inter_nonUnitsIn_eq_spanIn {A : Subalgebra Λ K} {p P : Ideal A} (hp : p.IsPrime) (hP : P.IsPrime) (hPp : P ≤ p) :
    {f | f ∈ localizationAt A p ∧ f ∈ nonUnitsIn (localizationAt A P)} = spanIn (localizationAt A p) (idealSet P) := by
  have hle : localizationAt A p ≤ localizationAt A P := (localizationAt_le_localizationAt_iff hp hP).2 hPp
  apply Set.Subset.antisymm
  · rintro f ⟨hf, hfn⟩
    rw [nonUnitsIn_localizationAt hP] at hfn
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hp).1 hf
    have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_not_mem hb
    have h1 : (a : K) ∈ spanIn (localizationAt A P) (idealSet P) := by
      have h2 := mul_mem_spanIn (R := localizationAt A P) (le_localizationAt A P b.2) hfn
      rwa [mul_div_cancel₀ _ hb0] at h2
    have haP : a ∈ P :=
      mem_of_mem_spanIn_of_isLocalizationOf (NormalAffineChart.isLocalizationOf_localizationAt hP) hP (fun s hs hsP => (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP s).1 hsP hs) h1
    rw [div_eq_inv_mul]
    exact mul_mem_spanIn (isUnitIn_localizationAt hb).2.2 (mem_spanIn_of_mem ⟨a, haP, rfl⟩)
  · intro f hf
    refine ⟨spanIn_subset (fun x hx => le_localizationAt A p (idealSet_subset P hx)) hf, ?_⟩
    rw [nonUnitsIn_localizationAt hP]
    exact AwayLocalization.spanIn_mono hle _ hf

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
