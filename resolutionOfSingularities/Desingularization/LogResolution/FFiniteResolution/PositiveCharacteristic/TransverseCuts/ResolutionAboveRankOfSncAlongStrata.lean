import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.SncAlongStrata
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem strictResolutionAboveRank_of_sncAlongStrata (hS : ResolveDeepStrataInduction k) (hF : StrataFiniteness k) (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (hO : StableUnderIdealOps k)
    (hE : ExistsLocalization k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) :
    ∀ n (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (N : ℕ) (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K)),
      SncAlongStrata A φ E m s D → (strataOutside A φ s D).ncard = n → StrictResolutionAboveRank A φ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A φ N E m s D hinv hn
  obtain ⟨hSet, hcod, hsm, hDf, hD⟩ := hinv
  have hUf := strataOutside_finite hF A φ E s D hSet.1
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact of_unresolved_eq_empty hO hN hV hI A φ E m s D ⟨hSet, hcod, hsm, hDf, hD⟩ ((Set.ncard_eq_zero hUf).1 hn)
  classical
  let f : Subalgebra k A.K → ℕ := fun ξ => if h : ∃ r, IsStratumGenericPoint A φ ξ r then Classical.choose h else 0
  have huniq := (hF A φ hSet.1.phi (isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals A hSet.1)).2.2.1
  let Rk : Set ℕ := {r | ∃ ξ, s + 1 < r ∧ IsStratumGenericPoint A φ ξ r ∧ ξ ∉ D}
  have hRkf : Rk.Finite := (hUf.image f).subset (by
    rintro r ⟨ξ, hsr, hξ, hn'⟩
    refine ⟨ξ, ⟨⟨r, hsr, hξ⟩, hn'⟩, ?_⟩
    have h : ∃ r, IsStratumGenericPoint A φ ξ r := ⟨r, hξ⟩
    simp only [f, dif_pos h]
    exact huniq ξ _ _ (Classical.choose_spec h) hξ)
  have hUne : (strataOutside A φ s D).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨ξ0, ⟨r0, hsr0, hξ0⟩, hn0⟩ := hUne
  obtain ⟨r, ⟨ξ, hsr, hξ, hξD⟩, hmax⟩ := Set.exists_max_image Rk id hRkf ⟨r0, ξ0, hsr0, hξ0, hn0⟩
  have hup : ∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ξ' ∈ D := by
    intro ξ' r' hr hst
    by_contra hn'
    have h := hmax r' ⟨ξ', by omega, hst, hn'⟩
    simp only [id] at h
    omega
  obtain ⟨I, hIst, hiso, hResolved⟩ := hS A φ N E D ξ r m s hSet hcod hsm hξ hsr hDf
    (fun ξ' h => ⟨by obtain ⟨⟨r', h1, h2⟩, -⟩ := hD ξ' h; exact ⟨r', by omega, h2⟩, (hD ξ' h).2⟩) hup
  obtain ⟨F', c', pp, hX, hL⟩ := exists_frame_space_eq_normalizedBlowup hE hN hV A I hIst
  have hk := hK A I F' c' pp hL
  obtain ⟨hpre', -, hstr⟩ := hk.2.2.2.2.2.2 N E φ hSet.1 hiso
  have hinF : ∀ ξ' r', IsStratumGenericPoint A φ ξ' r' → ξ' ∈ F'.X := fun ξ' r' h => by
    rw [hX]; exact hiso ξ' h.1 h.2.1
  have hU' : strataOutside (withFrame A F' c' pp) (pullback A.space φ) s (insert ξ D) = strataOutside A φ s D \ {ξ} := by
    ext ξ'
    constructor
    · rintro ⟨⟨r', h1, h2⟩, h3⟩
      exact ⟨⟨⟨r', h1, ((hstr ξ' r').1 h2).2⟩, fun h => h3 (Or.inr h)⟩, fun h => h3 (Or.inl h)⟩
    · rintro ⟨⟨⟨r', h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨r', h1, (hstr ξ' r').2 ⟨hinF ξ' r' h2, h2⟩⟩, ?_⟩
      rintro (h | h)
      exacts [h4 h, h3 h]
  have hξU : ξ ∈ strataOutside A φ s D := ⟨⟨r, hsr, hξ⟩, hξD⟩
  have hlt : (strataOutside (withFrame A F' c' pp) (pullback A.space φ) s (insert ξ D)).ncard < n := by
    rw [hU', Set.ncard_sdiff_singleton_of_mem hξU]; omega
  refine descend_of_isIsoOffLocus hK hM A φ I E s hSet.1 hiso F' c' pp hL hX
    (ih _ hlt (withFrame A F' c' pp) (pullback A.space φ) N (fun l => pullback A.space (E l)) m s (insert ξ D) ?_ rfl)
  refine ⟨⟨hpre', fun R hR => ⟨(hk.2.2.1 φ ⟨hSet.1.phi, fun R hR => (hSet.2 R hR).1⟩).2 R hR,
    fun l => (hk.2.2.1 (E l) ⟨hSet.1.st l, fun R hR => (hSet.2 R hR).2 l⟩).2 R hR⟩⟩,
    (hk.1 m s hcod hsm).1, (hk.1 m s hcod hsm).2, hDf.insert ξ, ?_⟩
  intro ξ' hmem
  have hst : ∃ r', s + 1 < r' ∧ IsStratumGenericPoint A φ ξ' r' := by
    rcases hmem with h | h
    · rw [h]; exact ⟨r, hsr, hξ⟩
    · exact (hD ξ' h).1
  obtain ⟨r', h1, h2⟩ := hst
  refine ⟨⟨r', h1, (hstr ξ' r').2 ⟨hinF ξ' r' h2, h2⟩⟩, fun R hR hle => ?_⟩
  have hR' : R ∈ normalizedBlowup A.space I := by rw [← hX]; exact hR
  exact (isSimpleNormalCrossingsAt_congr (hk.2.2.2.1 R hR)).2 (hResolved ξ' hmem R hR' hle)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
