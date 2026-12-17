import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StrictResolutionAboveRank
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_foldr_mulIdeal (hO : StableUnderIdealOps k) (A : LocalizedFrame k) {b : IdealSheaf k A.K} :
    ∀ {L : List (IdealSheaf k A.K)}, (∀ J ∈ b :: L, A.IsStable J) → A.IsStable (L.foldr mulIdeal b)
  | [], h => h b (by simp)
  | a :: L, h => ((hO A.K A.j A.F A.c).2 a _ (h a (by simp))
      (isStable_foldr_mulIdeal hO A (L := L) fun J hJ => h J (by simp only [List.mem_cons] at hJ ⊢; tauto))).2.1

def SncAlongStrata (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K)) :
    Prop :=
  IsPrincipalBoundaryComponentIdeals A φ E ∧ A.HasCodimLE m ∧ A.ResolvedForSmaller m s ∧ D.Finite ∧
  ∀ ξ' ∈ D, (∃ r', s + 1 < r' ∧ IsStratumGenericPoint A φ ξ' r') ∧ ∀ R ∈ A.space, R ≤ ξ' → GlobalPresentations.IsSimpleNormalCrossingsAt A.F.π R

def strataOutside (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (s : ℕ) (D : Set (Subalgebra k A.K)) : Set (Subalgebra k A.K) :=
  {ξ | (∃ r, s + 1 < r ∧ IsStratumGenericPoint A φ ξ r) ∧ ξ ∉ D}

theorem strataOutside_finite (hF : StrataFiniteness k) (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (s : ℕ)
    (D : Set (Subalgebra k A.K)) (hP : IsBoundaryComponentIdeals A φ E) : (strataOutside A φ s D).Finite :=
  (hF A φ hP.phi (isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals A hP)).2.1.subset (fun _ ⟨⟨r, _, h⟩, _⟩ => ⟨r, h⟩)

theorem of_unresolved_eq_empty (hO : StableUnderIdealOps k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (A : LocalizedFrame k)
    (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K))
    (hinv : SncAlongStrata A φ E m s D) (h0 : strataOutside A φ s D = ∅) : StrictResolutionAboveRank A φ s := by
  have hv := hN.var A.F.var A.F.idl
  have heq : normalizedBlowup A.space A.F.π = A.space := hV.eq_of_over hv.1 A.F.var hv.2.1.1
    (fun R hR => ⟨R, (hN.of_princ A.F.var A.F.idl hR).2 (A.pp R hR), dominates_refl R⟩)
  refine ⟨A.F.π, (hO A.K A.j A.F A.c).1, fun R hR _ => by rw [heq]; exact hR, ?_⟩
  intro ξ r hsr hξ R hR hle
  rw [heq] at hR
  have hD : ξ ∈ D := by
    by_contra hn
    have h : ξ ∈ strataOutside A φ s D := ⟨⟨r, hsr, hξ⟩, hn⟩
    rw [h0] at h
    exact h
  exact (isSimpleNormalCrossingsAt_congr (hI.pull_self A.F.var A.F.idl hR)).2 ((hinv.2.2.2.2 ξ hD).2 R hR hle)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
