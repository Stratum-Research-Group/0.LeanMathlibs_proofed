import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace WeightIdealValueSet
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.mem_spanIn_singleton_iff {L : Subalgebra k K} {x g : K} : x ∈ spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.algebraMap_mem_pullToExtension {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} {R' : Subalgebra k K} (hR' : R' ∈ X)
    (hd : Dominates (comapBase R) R') {h : K} (hh : h ∈ J R') : algebraMap K K' h ∈ pullToExtension X J R :=
  Submodule.subset_span ⟨h, ⟨R', hR', hd, hh⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.exists_dominated_of_mem_pullToExtension {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} {x : K'} (hx : x ∈ pullToExtension X J R)
    (h0 : x ≠ 0) : ∃ R' ∈ X, Dominates (comapBase R) R' := by
  by_contra hne
  push Not at hne
  have : ((algebraMap K K') '' {f | ∃ R' ∈ X, Dominates (comapBase R) R' ∧ f ∈ J R'}) = ∅ := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, ⟨R', hR', hd, -⟩, -⟩; exact hne R' hR' hd
  change x ∈ Submodule.span R _ at hx
  rw [this, Submodule.span_empty] at hx
  exact h0 ((Submodule.mem_bot _).1 hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.algebraMap_mem_pullToExtension_of_mem_span {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} {R' : Subalgebra k K} (hR' : R' ∈ X)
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.mem_spanIn_of_le {R₀ R : Subalgebra k K} (h : R₀ ≤ R) {S : Set K} {x : K} (hx : x ∈ spanIn R₀ S) :
    x ∈ spanIn R S := by
  change x ∈ Submodule.span R₀ S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem (Submodule.span R S)
  | add y z _ _ a b => exact Submodule.add_mem (Submodule.span R S) a b
  | smul c y _ a => exact Submodule.smul_mem (Submodule.span R S) (⟨c, h c.2⟩ : R) a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.pullToExtension_subset {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} (hJ : ∀ R' ∈ X, J R' ⊆ R') :
    pullToExtension X J R ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨f, ⟨R', hR', hd, hf⟩, rfl⟩ := hy; exact hd.1 (hJ R' hR' hf)
  | zero => exact zero_mem R
  | add y z _ _ a b => exact add_mem a b
  | smul c y _ a => exact mul_mem c.2 a
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.comapBase_comapBase (R : Subalgebra k K'') : comapBase (K := K) (comapBase (K := K') R) = comapBase (K := K) R := by
  ext x
  change algebraMap K' K'' (algebraMap K K' x) ∈ R ↔ algebraMap K K'' x ∈ R
  rw [← IsScalarTower.algebraMap_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.snoc_natCast_add_single_last {j : ℕ} (n : ℕ) :
    (Fin.snoc (0 : Fin j → ℤ) ((n : ℕ) : ℤ) : Fin (j + 1) → ℤ) + Pi.single (Fin.last j) 1 =
      Fin.snoc (0 : Fin j → ℤ) (((n + 1 : ℕ)) : ℤ) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.castSucc_ne_last]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.pow_mem_homogeneousComponent_snoc {j : ℕ} (G : TorusGrading k K'' (j + 1)) {T : K''} (hT : T ∈ G.pc (Pi.single (Fin.last j) 1)) (n : ℕ) :
    T ^ n ∈ G.pc (Fin.snoc (0 : Fin j → ℤ) ((n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
    have : (Fin.snoc (0 : Fin j → ℤ) ((0 : ℕ) : ℤ) : Fin (j + 1) → ℤ) = 0 := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [pow_zero, this]; exact G.one
  | succ n ih =>
    rw [pow_succ, ← snoc_natCast_add_single_last]; exact G.mul _ _ _ _ ih hT

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.exists_pow_mem_gradedIdeal {j : ℕ} (G : TorusGrading k K'' (j + 1)) (r : ℕ) {T : K''}
    (hT : T ∈ G.pc (Pi.single (Fin.last j) 1)) {R : Subalgebra k K''} (hTR : T ∈ R) : ∃ n : ℕ, T ^ n ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct G r R := by
  refine MonomialIdealLocalization.weightIdealProduct_induction G r (fun J => ∃ n : ℕ, T ^ n ∈ J R) ⟨0, ?_⟩ (fun l J ⟨n, hn⟩ => ⟨l + n, ?_⟩)
  · rw [pow_zero]; exact Submodule.subset_span (Set.mem_singleton _)
  · rw [pow_add]
    exact Submodule.subset_span ⟨T ^ l, Submodule.subset_span ⟨pow_mem hTR l, 0, pow_mem_homogeneousComponent_snoc G hT l⟩, T ^ n, hn, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.last_var_mem_of_mem_model {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''} (hT : X''.v (Fin.last l) = T)
    {Wp Vp : PointSpace k K''} (hWp : X''.F.IsBlowupModel Wp) (hVp : IsOpenSubspace Vp Wp) {R : Subalgebra k K''} (hR : R ∈ Vp) :
    T ∈ R := by
  obtain ⟨J, -, rfl⟩ := hWp
  obtain ⟨R₀, hR₀, hd₀⟩ := ToricResolution.SimplicialReduction.exists_dominates_of_mem_normalizedBlowup (hVp.1 hR)
  obtain ⟨I, -, -, -, hop⟩ := X''.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, hd₁⟩ := ToricResolution.SimplicialReduction.exists_dominates_of_mem_normalizedBlowup (hop.1 hR₀)
  obtain ⟨A, -, -, q, -, rfl⟩ := hR₁
  apply hd₀.1; apply hd₁.1
  apply MonomialIdealLocalization.le_localizationAt
  rw [← hT]; exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
end

end WeightIdealValueSet

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.weightIdealProductIsCosupported_of_chartPointsLocal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) : WeightIdealProductIsCosupported k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨-, -, -, -, -, -, -, hr, hv, ⟨-, -, hNc⟩, ⟨hDi, -, -⟩, hWp, hVp, -, -, hu, -, -⟩ := H
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hTl : X''.v (Fin.last l) = T := by rw [hv]; exact Fin.snoc_last _ _
  intro R hR
  have hTR : T ∈ R := WeightIdealValueSet.last_var_mem_of_mem_model X'' hTl hWp hVp hR
  obtain ⟨n, hn⟩ := WeightIdealValueSet.exists_pow_mem_gradedIdeal X''.F.G (r + 1) (hTl ▸ X''.degv (Fin.last l)) hTR
  have hloc : IsLocalSubalgebra R := by
    obtain ⟨A, -, hRA, -⟩ := hVp.2 R hR; exact (hB.spec_iff.mp hRA).1
  obtain ⟨m₁, m₂, h1, h2, hU⟩ := hu R hR
  set u := algebraMap K' K'' (m₂ / m₁) * T ^ (r + 1) with hu_def
  have hm₁ : algebraMap K' K'' m₁ ≠ 0 := by
    intro h0; apply hU.2.1; rw [hu_def, map_div₀, h0, div_zero, zero_mul]
  have hm₂ : algebraMap K' K'' m₂ ≠ 0 := by
    intro h0; apply hU.2.1; rw [hu_def, map_div₀, h0, zero_div, zero_mul]
  have hT0 : T ≠ 0 := by
    intro h0; apply hU.2.1; rw [hu_def, h0, zero_pow (Nat.succ_ne_zero _), mul_zero]
  have hm1eq : algebraMap K' K'' m₁ = u⁻¹ * (algebraMap K' K'' m₂ * T ^ (r + 1)) := by
    rw [hu_def, map_div₀]; field_simp
  obtain ⟨R', hR', hdR'⟩ := WeightIdealValueSet.exists_dominated_of_mem_pullToExtension (X := X'.F.X) (J := Nn)
    (by rw [h1]; exact Submodule.subset_span rfl) hm₁
  have hm₂R : algebraMap K' K'' m₂ ∈ R :=
    WeightIdealValueSet.pullToExtension_subset (fun R₁ hR₁ => ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset X'.F.var hDi hR₁) (by rw [h2]; exact Submodule.subset_span rfl)
  obtain ⟨R₃, hR₃, hd₃⟩ : ∃ R₃ ∈ F₀.X, Dominates (comapBase (K := K) R') R₃ := by
    obtain ⟨A, hA, hRA, hAX⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset X'.F.var hR'
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := X'.F.idl A hA hAX
    have : f ∈ X'.F.π R' := by rw [hS R' hRA]; exact Submodule.subset_span hfS
    rw [X'.piEq R' hR'] at this
    exact WeightIdealValueSet.exists_dominated_of_mem_pullToExtension this hf0
  have key : ∀ g : K, (∃ R₀ ∈ X''.F.X, Dominates R R₀ ∧ ∃ R₂ ∈ F₀.X, Dominates (comapBase (K := K) R₀) R₂ ∧
      g ∈ F₀.π R₂) → algebraMap K K'' g ∈ R ∧
      ∃ e : ℕ, (algebraMap K K'' g) ^ e ∈ Submodule.span R (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G (r + 1) R) := by
    rintro g ⟨R₀, -, hd₀, R₂, hR₂, hd₂, hg⟩
    have hgR₂ : g ∈ R₂ := ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset F₀.var F₀.idl hR₂ hg
    refine ⟨hd₀.1 (hd₂.1 hgR₂), ?_⟩
    have hS2 : Dominates (comapBase (K := K) R) R₂ := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd₀) hd₂
    have hS3 : Dominates (comapBase (K := K) R) R₃ := by
      rw [← WeightIdealValueSet.comapBase_comapBase (K' := K')]; exact ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdR') hd₃
    have he : R₂ = R₃ := hV.dom_eq F₀.var hR₂ hR₃ (CubeExtension.isLocalSubalgebra_comapBase hloc) hS2 hS3
    subst he
    have h1' : algebraMap K K' g ∈ pullback X'.F.X X'.F.π R' := by
      apply Submodule.subset_span
      refine ⟨R', hR', ⟨le_rfl, subset_rfl⟩, ?_⟩
      rw [X'.piEq R' hR']; exact WeightIdealValueSet.algebraMap_mem_pullToExtension hR₂ hd₃ hg
    obtain ⟨-, e, he⟩ := hNc R' hR' h1'
    have h3 := WeightIdealValueSet.algebraMap_mem_pullToExtension_of_mem_span (K := K') (K' := K'') hR' hdR' he
    rw [h1, WeightIdealValueSet.mem_spanIn_singleton_iff] at h3
    obtain ⟨c, hc, hce⟩ := h3
    rw [map_pow, ← IsScalarTower.algebraMap_apply, hm1eq] at hce
    have hcoef : (c * u⁻¹ * algebraMap K' K'' m₂ * T ^ r) ^ n ∈ R :=
      pow_mem (mul_mem (mul_mem (mul_mem hc hU.2.2) hm₂R) (pow_mem hTR _)) _
    refine ⟨e * n, ?_⟩
    have : (algebraMap K K'' g) ^ (e * n) = (c * u⁻¹ * algebraMap K' K'' m₂ * T ^ r) ^ n * T ^ n := by
      rw [pow_mul, hce, ← mul_pow, pow_succ]; ring
    rw [this]
    exact Submodule.smul_mem _ (⟨_, hcoef⟩ : R) (Submodule.subset_span hn)
  intro f hf
  have hgen : {x | ∃ R₀ ∈ X''.F.X, Dominates R R₀ ∧ x ∈ X''.F.π R₀} ⊆
      (Submodule.span R ((algebraMap K K'') '' {g | ∃ R₀ ∈ X''.F.X, Dominates R R₀ ∧ ∃ R₂ ∈ F₀.X,
        Dominates (comapBase (K := K) R₀) R₂ ∧ g ∈ F₀.π R₂}) : Set K'') := by
    rintro x ⟨R₀, hR₀, hd₀, hx⟩
    rw [X''.piEq R₀ hR₀] at hx
    apply WeightIdealValueSet.mem_spanIn_of_le hd₀.1
    change x ∈ Submodule.span R₀ _ at hx
    refine Submodule.span_mono (Set.image_mono ?_) hx
    rintro g ⟨R₂, hR₂, hd₂, hg⟩; exact ⟨R₀, hR₀, hd₀, R₂, hR₂, hd₂, hg⟩
  have hf' := (Submodule.span_le.mpr hgen) hf
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mem_and_exists_pow_mem_of_mem_span R (Submodule.span R (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G (r + 1) R))
    (by rintro x ⟨g, hg, rfl⟩; exact key g hg) f hf'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
