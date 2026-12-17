import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanInAndPointValues
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace WeightIdealPullback
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_spanIn_singleton_iff {L : Subalgebra k K} {x g : K} : x ∈ spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem algebraMap_mem_pullToExtension {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} {R' : Subalgebra k K} (hR' : R' ∈ X)
    (hd : Dominates (comapBase R) R') {h : K} (hh : h ∈ J R') : algebraMap K K' h ∈ pullToExtension X J R :=
  Submodule.subset_span ⟨h, ⟨R', hR', hd, hh⟩, rfl⟩

theorem exists_dominates_of_mem_pullToExtension {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} {x : K'} (hx : x ∈ pullToExtension X J R)
    (h0 : x ≠ 0) : ∃ R' ∈ X, Dominates (comapBase R) R' := by
  by_contra hne
  push Not at hne
  have : ((algebraMap K K') '' {f | ∃ R' ∈ X, Dominates (comapBase R) R' ∧ f ∈ J R'}) = ∅ := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, ⟨R', hR', hd, -⟩, -⟩
    exact hne R' hR' hd
  change x ∈ Submodule.span R _ at hx
  rw [this, Submodule.span_empty] at hx
  exact h0 ((Submodule.mem_bot _).1 hx)

theorem algebraMap_mem_pullToExtension_of_mem_spanIn {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} {R' : Subalgebra k K} (hR' : R' ∈ X)
    (hd : Dominates (comapBase R) R') {x : K} (hx : x ∈ spanIn R' (J R')) : algebraMap K K' x ∈ pullToExtension X J R := by
  change x ∈ Submodule.span R' (J R') at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact algebraMap_mem_pullToExtension hR' hd hy
  | zero => rw [map_zero]; exact zero_mem (Submodule.span R _)
  | add y z _ _ a b => rw [map_add]; exact Submodule.add_mem (Submodule.span R _) a b
  | smul c y _ a =>
    have hc : algebraMap K K' (c : K) ∈ R := hd.1 c.2
    change algebraMap K K' ((c : K) * y) ∈ Submodule.span R _
    rw [map_mul]
    exact Submodule.smul_mem (Submodule.span R _) (⟨_, hc⟩ : R) a

theorem mem_spanIn_of_le {R₀ R : Subalgebra k K} (h : R₀ ≤ R) {S : Set K} {x : K} (hx : x ∈ spanIn R₀ S) :
    x ∈ spanIn R S := by
  change x ∈ Submodule.span R₀ S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem (Submodule.span R S)
  | add y z _ _ a b => exact Submodule.add_mem (Submodule.span R S) a b
  | smul c y _ a => exact Submodule.smul_mem (Submodule.span R S) (⟨c, h c.2⟩ : R) a

theorem pullToExtension_subset {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} (hJ : ∀ R' ∈ X, J R' ⊆ R') :
    pullToExtension X J R ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, ⟨R', hR', hd, hf⟩, rfl⟩ := hy
    exact hd.1 (hJ R' hR' hf)
  | zero => exact zero_mem R
  | add y z _ _ a b => exact add_mem a b
  | smul c y _ a => exact mul_mem c.2 a
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem comapBase_comapBase (R : Subalgebra k K'') : comapBase (K := K) (comapBase (K := K') R) = comapBase (K := K) R := by
  ext x
  change algebraMap K' K'' (algebraMap K K' x) ∈ R ↔ algebraMap K K'' x ∈ R
  rw [← IsScalarTower.algebraMap_apply]

theorem snoc_natCast_add_single_last {j : ℕ} (n : ℕ) :
    (Fin.snoc (0 : Fin j → ℤ) ((n : ℕ) : ℤ) : Fin (j + 1) → ℤ) + Pi.single (Fin.last j) 1 =
      Fin.snoc (0 : Fin j → ℤ) (((n + 1 : ℕ)) : ℤ) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.castSucc_ne_last]

theorem pow_mem_piece_snoc {j : ℕ} (G : TorusGrading k K'' (j + 1)) {T : K''} (hT : T ∈ G.pc (Pi.single (Fin.last j) 1)) (n : ℕ) :
    T ^ n ∈ G.pc (Fin.snoc (0 : Fin j → ℤ) ((n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
    have : (Fin.snoc (0 : Fin j → ℤ) ((0 : ℕ) : ℤ) : Fin (j + 1) → ℤ) = 0 := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [pow_zero, this]
    exact G.one
  | succ n ih =>
    rw [pow_succ, ← snoc_natCast_add_single_last]
    exact G.mul _ _ _ _ ih hT

theorem exists_pow_mem_weightIdealProduct {j : ℕ} (G : TorusGrading k K'' (j + 1)) (r : ℕ) {T : K''}
    (hT : T ∈ G.pc (Pi.single (Fin.last j) 1)) {R : Subalgebra k K''} (hTR : T ∈ R) : ∃ n : ℕ, T ^ n ∈ weightIdealProduct G r R := by
  refine MonomialIdealLocalization.weightIdealProduct_induction G r (fun J => ∃ n : ℕ, T ^ n ∈ J R) ⟨0, ?_⟩ (fun l J ⟨n, hn⟩ => ⟨l + n, ?_⟩)
  · rw [pow_zero]
    exact Submodule.subset_span (Set.mem_singleton _)
  · rw [pow_add]
    exact Submodule.subset_span ⟨T ^ l, Submodule.subset_span ⟨pow_mem hTR l, 0, pow_mem_piece_snoc G hT l⟩, T ^ n, hn, rfl⟩

theorem var_last_mem_of_isOpenSubspace {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''} (hT : X''.v (Fin.last l) = T)
    {Wp Vp : PointSpace k K''} (hWp : X''.F.IsBlowupModel Wp) (hVp : IsOpenSubspace Vp Wp) {R : Subalgebra k K''} (hR : R ∈ Vp) :
    T ∈ R := by
  obtain ⟨J, -, rfl⟩ := hWp
  obtain ⟨R₀, hR₀, hd₀⟩ := ToricResolution.SimplicialReduction.exists_dominates_of_mem_normalizedBlowup (hVp.1 hR)
  obtain ⟨I, -, -, -, hop⟩ := X''.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, hd₁⟩ := ToricResolution.SimplicialReduction.exists_dominates_of_mem_normalizedBlowup (hop.1 hR₀)
  obtain ⟨A, -, -, q, -, rfl⟩ := hR₁
  apply hd₀.1
  apply hd₁.1
  apply MonomialIdealLocalization.le_localizationAt
  rw [← hT]
  exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
end

end WeightIdealPullback

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
