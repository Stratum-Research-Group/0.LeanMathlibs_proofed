import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SpanOfNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

lemma spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro z hz
  unfold spanIn at hz
  induction hz using Submodule.span_induction with
  | mem s hs => exact h hs
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def]; exact mul_mem r.2 ha

lemma pullback_subset {X : PointSpace k K} {π : IdealSheaf k K} (hsub : ∀ R ∈ X, π R ⊆ R) (R' : Subalgebra k K) :
    pullback X π R' ⊆ R' := by
  apply spanIn_subset
  rintro f ⟨R, hR, hd, hf⟩
  exact hd.1 (hsub R hR hf)

lemma radicalIn_eq_of_one_mem {R : Subalgebra k K} {S T : Set K} (hS : (1 : K) ∈ spanIn R S) (hT : (1 : K) ∈ spanIn R T) :
    radicalIn R S = radicalIn R T := by
  ext f
  constructor
  · rintro ⟨hf, -⟩
    exact ⟨hf, 0, by rwa [pow_zero]⟩
  · rintro ⟨hf, -⟩
    exact ⟨hf, 0, by rwa [pow_zero]⟩

lemma mem_spanIn_one_iff {R : Subalgebra k K} {z : K} : z ∈ spanIn R {1} ↔ z ∈ R := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro h
    exact ⟨⟨z, h⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

variable [IsNoetherianRing k] [FaithfulSMul k K]

lemma subset_of_isCoherentIdeal {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K} (hπ : IsCoherentIdeal X π) {R : Subalgebra k K} (hR : R ∈ X) :
    π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := exists_isNormalAffineChart_mem_spec hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  exact spanIn_subset fun s hs => NormalAffineChart.le_of_mem_spec hRA (hSA hs)

lemma isSncAt_of_one_mem {π : IdealSheaf k K} {R : Subalgebra k K} [IsRegularLocalRing R] (h1 : (1 : K) ∈ spanIn R (π R)) :
    IsSncAt π R := by
  obtain ⟨c, y, hyR, hmax, hdim⟩ := ToricExtensionRegularity.exists_nonUnitsIn_eq_spanIn_of_isRegularLocalRing (chartAxioms_of_isNoetherianRing k) (R := R)
  refine isSncAt_of_span_eq_nonUnitsIn (t := 0) Fin.elim0 y (fun i => i.elim0) hyR (fun i => i.elim0) ?_ (by rw [hdim]; simp) ?_
  · rw [Set.range_eq_empty, Set.empty_union]
    exact hmax
  · rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact radicalIn_eq_of_one_mem h1 (Submodule.subset_span rfl)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
