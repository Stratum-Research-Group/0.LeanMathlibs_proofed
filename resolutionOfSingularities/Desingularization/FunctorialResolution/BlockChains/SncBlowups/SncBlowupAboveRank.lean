import Desingularization.SemistableReduction.SncBlowups.SncBlowupAboveRank
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncAlongStrata
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.existsSncBlowupAboveRank_of_isSncAlongStrataSet (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties k) (hK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k) (hM : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k) (hO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k)
    (hE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) :
    ∀ n (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K)),
      _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.IsSncAlongStrataSet A φ E m s D → (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn A φ s D).ncard = n → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.ExistsSncBlowupAboveRank A φ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A φ N E m s D hinv hn
  obtain ⟨hSet, hcod, hsm, hDf, hD⟩ := hinv
  have hUf := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.finite_strataAboveRankNotIn hF A φ E s D hSet.1
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.existsSncBlowupAboveRank_of_strataAboveRankNotIn_eq_empty hO hN hV hI A φ E m s D ⟨hSet, hcod, hsm, hDf, hD⟩ ((Set.ncard_eq_zero hUf).1 hn)
  classical
  let f : Subalgebra k A.K → ℕ := fun ξ => if h : ∃ r, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r then Classical.choose h else 0
  have huniq := (hF A φ hSet.1.phi (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.isRegularWithNormalCrossings_of_isSncOffLocus A hSet.1)).2.2.1
  let Rk : Set ℕ := {r | ∃ ξ, s < r ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r ∧ ξ ∉ D}
  have hRkf : Rk.Finite := (hUf.image f).subset (by
    rintro r ⟨ξ, hsr, hξ, hn'⟩
    refine ⟨ξ, ⟨⟨r, hsr, hξ⟩, hn'⟩, ?_⟩
    have h : ∃ r, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r := ⟨r, hξ⟩
    simp only [f, dif_pos h]
    exact huniq ξ _ _ (Classical.choose_spec h) hξ)
  have hUne : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn A φ s D).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨ξ0, ⟨r0, hsr0, hξ0⟩, hn0⟩ := hUne
  obtain ⟨r, ⟨ξ, hsr, hξ, hξD⟩, hmax⟩ := Set.exists_max_image Rk id hRkf ⟨r0, ξ0, hsr0, hξ0, hn0⟩
  have hup : ∀ ξ' r', r < r' → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ' r' → ξ' ∈ D := by
    intro ξ' r' hr hst
    by_contra hn'
    have h := hmax r' ⟨ξ', by omega, hst, hn'⟩
    simp only [id] at h
    omega
  obtain ⟨I, hIst, hiso, hResolved⟩ := hS A φ N E D ξ r m s hSet hcod hsm hξ hsr hDf
    (fun ξ' h => ⟨by obtain ⟨⟨r', h1, h2⟩, -⟩ := hD ξ' h; exact ⟨r', by omega, h2⟩, (hD ξ' h).2⟩) hup
  obtain ⟨F', c', pp, hX, hL⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.exists_localization_frame_normalizedBlowup hE hN hV A I hIst
  have hk := hK A I F' c' pp hL
  obtain ⟨hpre', -, hstr⟩ := hk.2.2.2.2.2.2 N E φ hSet.1 hiso
  have hinF : ∀ ξ' r', _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ' r' → ξ' ∈ F'.X := fun ξ' r' h => by
    rw [hX]; exact hiso ξ' h.1 h.2.1
  have hU' : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) s (insert ξ D) = _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn A φ s D \ {ξ} := by
    ext ξ'
    constructor
    · rintro ⟨⟨r', h1, h2⟩, h3⟩
      exact ⟨⟨⟨r', h1, ((hstr ξ' r').1 h2).2⟩, fun h => h3 (Or.inr h)⟩, fun h => h3 (Or.inl h)⟩
    · rintro ⟨⟨⟨r', h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨r', h1, (hstr ξ' r').2 ⟨hinF ξ' r' h2, h2⟩⟩, ?_⟩
      rintro (h | h)
      exacts [h4 h, h3 h]
  have hξU : ξ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn A φ s D := ⟨⟨r, hsr, hξ⟩, hξD⟩
  have hlt : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) s (insert ξ D)).ncard < n := by
    rw [hU', Set.ncard_sdiff_singleton_of_mem hξU]; omega
  refine _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.existsSncBlowupAboveRank_of_frameLocalization hK hM A φ I E s hSet.1 hiso F' c' pp hL hX
    (ih _ hlt (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) N (fun l => Desingularization.LogRegularModels.pullback A.space (E l)) m s (insert ξ D) ?_ rfl)
  refine ⟨⟨hpre', fun R hR => ⟨(hk.2.2.1 φ ⟨hSet.1.phi, fun R hR => (hSet.2 R hR).1⟩).2 R hR,
    fun l => (hk.2.2.1 (E l) ⟨hSet.1.st l, fun R hR => (hSet.2 R hR).2 l⟩).2 R hR⟩⟩,
    (hk.1 m s hcod hsm).1, (hk.1 m s hcod hsm).2, hDf.insert ξ, ?_⟩
  intro ξ' hmem
  have hst : ∃ r', s < r' ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ' r' := by
    rcases hmem with h | h
    · rw [h]; exact ⟨r, hsr, hξ⟩
    · exact (hD ξ' h).1
  obtain ⟨r', h1, h2⟩ := hst
  refine ⟨⟨r', h1, (hstr ξ' r').2 ⟨hinF ξ' r' h2, h2⟩⟩, fun R hR hle => ?_⟩
  have hR' : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I := by rw [← hX]; exact hR
  exact (isRegularWithNormalCrossings_congr (hk.2.2.2.1 R hR)).2 (hResolved ξ' hmem R hR' hle)
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
