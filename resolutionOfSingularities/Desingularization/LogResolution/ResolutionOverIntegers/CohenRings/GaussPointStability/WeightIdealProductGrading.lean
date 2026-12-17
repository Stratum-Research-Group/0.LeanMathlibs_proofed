import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousUnitGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealCosupport
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealGenerators end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealGenerators
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace WeightIdealProductGenerators
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealGenerators
section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators.spanIn_one_eq_unitIdeal : (fun R : Subalgebra k K'' => spanIn R {(1 : K'')}) = unitIdeal := by
  funext R; ext x
  change x ∈ spanIn R {1} ↔ x ∈ R
  rw [mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩; simpa using hc
  · intro hx; exact ⟨x, hx, (mul_one x).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators.isCoherentIdeal_and_isHomogeneousIdeal_weightIdealProduct [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ} {s : Fin e → k}
    {t : Fin mt → k} {φ : k →+* k} (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hI : IdealSheafProperties k) {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'} {X'' : FrameOverBase F₀ (l + 1) K''} {Nn Dd : IdealSheaf k K'} {r : ℕ}
    {T : K''} {Wp Vp : PointSpace k K''} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp) :
    IsCoherentIdeal Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) ∧ X''.F.G.IsHomogeneousIdeal Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) := by
  have H' := H
  obtain ⟨-, -, -, -, -, -, -, hr, hv, -, -, hWp, hVp, -, hinv, -, -, -⟩ := H
  have hTl : X''.v (Fin.last l) = T := by rw [hv]; exact Fin.snoc_last _ _
  have hT : T ∈ X''.F.G.pc (Pi.single (Fin.last l) 1) := hTl ▸ X''.degv (Fin.last l)
  have hT0 : T ≠ 0 := hTl ▸ X''.indep.ne_zero (Fin.last l)
  have hIw : ∀ lw : ℕ, IsCoherentIdeal Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal X''.F.G lw) ∧ X''.F.G.IsHomogeneousIdeal Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal X''.F.G lw) := by
    intro lw
    have key : ∀ R ∈ Vp, ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ X''.F.G.IsHomogeneous A ∧ R ∈ spec A ∧
        IsGeneratedOn A (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal X''.F.G lw) (homogeneousGeneratorsOfWeightMod X''.F.G A r lw) ∧ T ^ lw ∈ homogeneousGeneratorsOfWeightMod X''.F.G A r lw := by
      intro R hR
      obtain ⟨A, hA, hAi, hRA, hAV⟩ := hinv R hR
      have hTA : T ∈ A := hB.mem_local.2 fun R' hR' => WeightIdealValueSet.last_var_mem_of_mem_model X'' hTl hWp hVp (hAV hR')
      refine ⟨A, hA, hAi, hRA, isGeneratedOn_weightIdeal hG X''.F.G hAi hr (fun R' hR' => exists_isUnitIn_mem_piece_last_eq hB H' (hAV hR')) lw,
        pow_mem hTA lw, lw • Pi.single (Fin.last l) 1, 0, pow_mem_piece_nsmul _ hT lw, by simp⟩
    constructor
    · exact hI.loc fun R hR => by
        obtain ⟨A, hA, -, hRA, hg, hT'⟩ := key R hR
        exact ⟨A, _, hA, hRA, hg, _, hT', pow_ne_zero _ hT0⟩
    · exact hI.inv_loc fun R hR => by
        obtain ⟨A, hA, hAi, hRA, hg, -⟩ := key R hR
        exact ⟨A, _, hA, hAi, hRA, hg, fun f hf => by obtain ⟨-, m, -, hm, -⟩ := hf; exact ⟨m, hm⟩⟩
  refine MonomialIdealLocalization.weightIdealProduct_induction X''.F.G r (fun J => IsCoherentIdeal Vp J ∧ X''.F.G.IsHomogeneousIdeal Vp J) ?_ ?_
  · rw [spanIn_one_eq_unitIdeal]
    exact ⟨(hI.ops (hIw 0).1 (hIw 0).1).2.2.2.2, (hI.ops_inv (hIw 0).1 (hIw 0).2 (hIw 0).2).2.2.2.2⟩
  · rintro lw J ⟨h1, h2⟩
    exact ⟨(hI.ops (hIw lw).1 h1).1, (hI.ops_inv (hIw lw).1 (hIw lw).2 h2).1⟩
end
end WeightIdealProductGenerators

variable (k : Type u) [CommRing k] [IsLocalRing k]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.weightIdealProductIsCoherent_of_gradingProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hI : IdealSheafProperties k) : WeightIdealProductIsCoherent k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  exact (WeightIdealProductGenerators.isCoherentIdeal_and_isHomogeneousIdeal_weightIdealProduct hB hG hI H).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.weightIdealProductIsHomogeneous_of_gradingProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hI : IdealSheafProperties k) : WeightIdealProductIsHomogeneous k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  exact (WeightIdealProductGenerators.isCoherentIdeal_and_isHomogeneousIdeal_weightIdealProduct hB hG hI H).2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
