import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularityOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealCosupport
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RatioLevelIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorusQuotientPullbackPrincipal end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorusQuotientPullbackPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace BoundaryIdealPullback
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BoundaryIdealPullback.spanIn_empty (S : Subalgebra k K) : spanIn S (∅ : Set K) = spanIn S {0} := by
  unfold spanIn
  rw [Submodule.span_empty, Submodule.span_zero_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BoundaryIdealPullback.exists_pullToExtension_eq_spanIn_singleton (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K}
    (hJ : ∀ R ∈ X, ∃ g, J R = spanIn R {g}) {R₀ : Subalgebra k K'} (hl : IsLocalSubalgebra (comapBase (K := K) R₀)) :
    ∃ g, pullToExtension X J R₀ = spanIn R₀ {g} := by
  by_cases h2 : ∃ R₂ ∈ X, Dominates (comapBase (K := K) R₀) R₂
  · obtain ⟨R₂, hR₂, hd₂⟩ := h2
    obtain ⟨g, hg⟩ := hJ R₂ hR₂
    refine ⟨algebraMap K K' g, ?_⟩
    unfold pullToExtension spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨f, ⟨R₃, hR₃, hd₃, hf⟩, rfl⟩
      have he : R₃ = R₂ := hV.dom_eq hX hR₃ hR₂ hl hd₃ hd₂
      subst he
      rw [hg, WeightIdealValueSet.mem_spanIn_singleton_iff] at hf
      obtain ⟨c, hc, rfl⟩ := hf
      have hcR : algebraMap K K' c ∈ R₀ := hd₂.1 hc
      rw [map_mul]
      exact Submodule.smul_mem _ (⟨_, hcR⟩ : R₀) (Submodule.subset_span rfl)
    · rw [Submodule.span_le]
      rintro x rfl
      apply Submodule.subset_span
      refine ⟨g, ⟨R₂, hR₂, hd₂, ?_⟩, rfl⟩
      rw [hg]
      exact Submodule.subset_span rfl
  · refine ⟨0, ?_⟩
    have : ((algebraMap K K') '' {f | ∃ R ∈ X, Dominates (comapBase (K := K) R₀) R ∧ f ∈ J R}) = ∅ := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨f, ⟨R₂, hR₂, hd, -⟩, -⟩
      exact h2 ⟨R₂, hR₂, hd⟩
    unfold pullToExtension
    rw [this]
    exact spanIn_empty R₀

end
end BoundaryIdealPullback

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BoundaryIdealPullback.exists_pullback_boundaryIdeal_eq_spanIn_of_mem_normalizedBlowup (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hI : IdealSheafProperties k) :
    ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  ∀ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r), ∃ g, pullback X''.F.X X''.F.π R = spanIn R {g} := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨J, -, hWeq⟩, hVp, -, -, -, hsnc, -⟩ := H
  intro R' hR'
  obtain ⟨R, hR, -, -, -, A, -, hR'A, hdom⟩ := hR'
  have hlocR' : IsLocalSubalgebra R' := (hB.spec_iff.mp hR'A).1
  have hRW : R ∈ Wp := hVp.1 hR
  rw [hWeq] at hRW
  obtain ⟨R₀, hR₀, -, -, -, B, -, hRB, hd₀⟩ := hRW
  have hlocR : IsLocalSubalgebra R := (hB.spec_iff.mp hRB).1
  exact RatioLevelIdeal.isPrincipalAt_pullback_of_dominates hI X''.F.var hR₀ hlocR hlocR' hd₀ hdom (hsnc R hR).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BoundaryIdealPullback.exists_pullback_boundaryIdeal_eq_spanIn_of_mem_torusQuotient (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) :
    ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)), ∃ g, pullback X'.F.X X'.F.π R = spanIn R {g} := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨-, -, -, -, hBase, -⟩ := H
  obtain ⟨-, hsncB⟩ := hBase
  intro S hS
  obtain ⟨R', hR', rfl⟩ := hS
  obtain ⟨-, -, -, -, -, A, -, hR'A, -⟩ := hR'
  have hlocS : IsLocalSubalgebra (comapBase (K := K') R') := CubeExtension.isLocalSubalgebra_comapBase (hB.spec_iff.mp hR'A).1
  by_cases h0 : ∃ R₀ ∈ X'.F.X, Dominates (comapBase (K := K') R') R₀
  · obtain ⟨R₀, hR₀, hd⟩ := h0
    rw [hI.pull_at X'.F.var hR₀ hlocS hd, X'.piEq R₀ hR₀]
    obtain ⟨A₀, -, hRA₀, -⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset X'.F.var hR₀
    have hl₀ : IsLocalSubalgebra (comapBase (K := K) R₀) := CubeExtension.isLocalSubalgebra_comapBase (hB.spec_iff.mp hRA₀).1
    obtain ⟨g, hg⟩ := BoundaryIdealPullback.exists_pullToExtension_eq_spanIn_singleton hV F₀.var (fun R hR => (hsncB R hR).2) hl₀
    exact ⟨g, by rw [hg, RatioLevelIdeal.spanIn_spanIn_of_le hd.1]⟩
  · refine ⟨0, ?_⟩
    have : {f | ∃ R₀ ∈ X'.F.X, Dominates (comapBase (K := K') R') R₀ ∧ f ∈ X'.F.π R₀} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R₀, hR₀, hd, -⟩
      exact h0 ⟨R₀, hR₀, hd⟩
    unfold pullback
    rw [this]
    exact BoundaryIdealPullback.spanIn_empty _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.blowupIsLogRegularPrincipal_of_blowupIsLogRegular (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hI : IdealSheafProperties k) (hG : BlowupIsLogRegular k) : BlowupIsLogRegularPrincipal k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR
  exact ⟨hG K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR,
    BoundaryIdealPullback.exists_pullback_boundaryIdeal_eq_spanIn_of_mem_normalizedBlowup k hB hI K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.torusQuotientIsLogRegularPrincipal_of_torusQuotientIsLogRegular (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hG : TorusQuotientIsLogRegular k) : TorusQuotientIsLogRegularPrincipal k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR
  exact ⟨hG K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR,
    BoundaryIdealPullback.exists_pullback_boundaryIdeal_eq_spanIn_of_mem_torusQuotient k hB hV hI K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
