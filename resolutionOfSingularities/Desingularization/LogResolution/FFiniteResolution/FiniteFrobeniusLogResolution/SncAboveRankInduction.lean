import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.StratumResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ProductIdealPrincipality
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W := ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem exists_localization_normalizedBlowup_of_isStable (hE : ExistsLocalization k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (A : LocalizedFrame k) (J : IdealSheaf k A.K) (hJ : A.IsStable J) :
    ∃ (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealPrincipal F'), F'.X = normalizedBlowup A.space J ∧
      BallAppending.IsLocalization A.F F' A.c c' J := by
  have hv := hN.var A.F.var hJ.1.1
  obtain ⟨F', c', hX, hL, pp⟩ := hE A J (normalizedBlowup A.space J) hJ (isOpenIn_self hV hv.1) ⟨⊤, hV.top hv.1⟩
    (hv.2.2.2 A.F.G A.F.inv hJ.1.2.1)
  exact ⟨F', c', pp, hX, hL⟩

def SncAboveRank (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (s : ℕ) : Prop :=
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ r, s < r → IsStratumGenericPoint A φ ξ r → ∀ R ∈ normalizedBlowup A.space I, R ≤ ξ → GlobalPresentations.IsSimpleNormalCrossingsAt A.boundaryIdeal R

theorem sncAboveRank_of_sncAboveRank_withFrame (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (A : LocalizedFrame k) {N : ℕ} (φ J : IdealSheaf k A.K) (E : Fin N → IdealSheaf k A.K)
    (s : ℕ) (hP : IsBoundaryComponentIdeals A φ E) (hJ : IsIsoOffLocus A φ J) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X)
    (pp : BoundaryIdealPrincipal F') (hL : BallAppending.IsLocalization A.F F' A.c c' J) (hX : F'.X = normalizedBlowup A.space J)
    (hG : SncAboveRank (withFrame A F' c' pp) (pullback A.space φ) s) : SncAboveRank A φ s := by
  obtain ⟨I', hI', hiso, hSnc⟩ := hG
  obtain ⟨⟨I, hI, hnbl⟩, -⟩ := hM A J F' c' hL hX I' hI'
  have hk := hK A J F' c' pp hL
  obtain ⟨-, hiff, hstr⟩ := hk.2.2.2.2.2.2 N E φ hP hJ
  refine ⟨I, hI, ?_, ?_⟩
  · intro R hR h1
    rw [hnbl]
    have hRX : R ∈ F'.X := hX ▸ hJ R hR h1
    exact hiso R hRX ((hiff R hRX).2 ⟨hR, h1⟩)
  · intro ξ r hsr hξ R hR hle
    have hξX : ξ ∈ F'.X := hX ▸ hJ ξ hξ.1 hξ.2.1
    rw [hnbl] at hR
    have h := hSnc ξ r hsr ((hstr ξ r).2 ⟨hξX, hξ⟩) R hR hle
    exact (isSimpleNormalCrossingsAt_congr (hk.2.2.2.2.1 I' R hR hI'.1.1)).1 h

theorem isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals (A : LocalizedFrame k) {N : ℕ} {φ : IdealSheaf k A.K} {E : Fin N → IdealSheaf k A.K} (hP : IsBoundaryComponentIdeals A φ E) :
    ∀ R ∈ A.space, (1 : A.K) ∈ φ R → GlobalPresentations.IsSimpleNormalCrossingsAt A.F.π R := by
  intro R hR h1
  obtain ⟨C, -, hC, -⟩ := hP.loc R hR h1
  exact ⟨C, hC⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_foldr_mulIdeal (hO : StableUnderIdealOps k) (A : LocalizedFrame k) {b : IdealSheaf k A.K} :
    ∀ {L : List (IdealSheaf k A.K)}, (∀ J ∈ b :: L, A.IsStable J) → A.IsStable (L.foldr mulIdeal b)
  | [], h => h b (by simp)
  | a :: L, h => ((hO A.K A.j A.F A.c).2 a _ (h a (by simp))
      (isStable_foldr_mulIdeal hO A (L := L) fun J hJ => h J (by simp only [List.mem_cons] at hJ ⊢; tauto))).2.1

def SncStrataInvariant (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K)) :
    Prop :=
  IsPrincipalBoundaryComponentIdeals A φ E ∧ A.HasCodimLE m ∧ A.ResolvedForSmaller m s ∧ D.Finite ∧
  ∀ ξ' ∈ D, (∃ r', s < r' ∧ IsStratumGenericPoint A φ ξ' r') ∧ ∀ R ∈ A.space, R ≤ ξ' → GlobalPresentations.IsSimpleNormalCrossingsAt A.F.π R

def remainingStrata (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (s : ℕ) (D : Set (Subalgebra k A.K)) : Set (Subalgebra k A.K) :=
  {ξ | (∃ r, s < r ∧ IsStratumGenericPoint A φ ξ r) ∧ ξ ∉ D}

theorem remainingStrata_finite (hF : StrataFiniteness k) (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (s : ℕ)
    (D : Set (Subalgebra k A.K)) (hP : IsBoundaryComponentIdeals A φ E) : (remainingStrata A φ s D).Finite :=
  (hF A φ hP.phi (isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals A hP)).2.1.subset (fun _ ⟨⟨r, _, h⟩, _⟩ => ⟨r, h⟩)

theorem sncAboveRank_of_remainingStrata_eq_empty (hO : StableUnderIdealOps k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (A : LocalizedFrame k)
    (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K))
    (hinv : SncStrataInvariant A φ E m s D) (h0 : remainingStrata A φ s D = ∅) : SncAboveRank A φ s := by
  have hv := hN.var A.F.var A.F.idl
  have heq : normalizedBlowup A.space A.F.π = A.space := hV.eq_of_over hv.1 A.F.var hv.2.1.1
    (fun R hR => ⟨R, (hN.of_princ A.F.var A.F.idl hR).2 (A.pp R hR), dominates_refl R⟩)
  refine ⟨A.F.π, (hO A.K A.j A.F A.c).1, fun R hR _ => by rw [heq]; exact hR, ?_⟩
  intro ξ r hsr hξ R hR hle
  rw [heq] at hR
  have hD : ξ ∈ D := by
    by_contra hn
    have h : ξ ∈ remainingStrata A φ s D := ⟨⟨r, hsr, hξ⟩, hn⟩
    rw [h0] at h; exact h
  exact (isSimpleNormalCrossingsAt_congr (hI.pull_self A.F.var A.F.idl hR)).2 ((hinv.2.2.2.2 ξ hD).2 R hR hle)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem sncAboveRank_of_sncStrataInvariant (hS : ExistsStableIdealSncAlongInsertedStratum k) (hF : StrataFiniteness k) (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (hO : StableUnderIdealOps k)
    (hE : ExistsLocalization k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) :
    ∀ n (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (N : ℕ) (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K)),
      SncStrataInvariant A φ E m s D → (remainingStrata A φ s D).ncard = n → SncAboveRank A φ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A φ N E m s D hinv hn
  obtain ⟨hSet, hcod, hsm, hDf, hD⟩ := hinv
  have hUf := remainingStrata_finite hF A φ E s D hSet.1
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact sncAboveRank_of_remainingStrata_eq_empty hO hN hV hI A φ E m s D ⟨hSet, hcod, hsm, hDf, hD⟩ ((Set.ncard_eq_zero hUf).1 hn)
  classical
  let f : Subalgebra k A.K → ℕ := fun ξ => if h : ∃ r, IsStratumGenericPoint A φ ξ r then Classical.choose h else 0
  have huniq := (hF A φ hSet.1.phi (isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals A hSet.1)).2.2.1
  let Rk : Set ℕ := {r | ∃ ξ, s < r ∧ IsStratumGenericPoint A φ ξ r ∧ ξ ∉ D}
  have hRkf : Rk.Finite := (hUf.image f).subset (by
    rintro r ⟨ξ, hsr, hξ, hn'⟩
    refine ⟨ξ, ⟨⟨r, hsr, hξ⟩, hn'⟩, ?_⟩
    have h : ∃ r, IsStratumGenericPoint A φ ξ r := ⟨r, hξ⟩
    simp only [f, dif_pos h]
    exact huniq ξ _ _ (Classical.choose_spec h) hξ)
  have hUne : (remainingStrata A φ s D).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨ξ0, ⟨r0, hsr0, hξ0⟩, hn0⟩ := hUne
  obtain ⟨r, ⟨ξ, hsr, hξ, hξD⟩, hmax⟩ := Set.exists_max_image Rk id hRkf ⟨r0, ξ0, hsr0, hξ0, hn0⟩
  have hup : ∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ξ' ∈ D := by
    intro ξ' r' hr hst
    by_contra hn'
    have h := hmax r' ⟨ξ', by omega, hst, hn'⟩
    simp only [id] at h
    omega
  obtain ⟨I, hIst, hiso, hSnc⟩ := hS A φ N E D ξ r m s hSet hcod hsm hξ hsr hDf
    (fun ξ' h => ⟨by obtain ⟨⟨r', h1, h2⟩, -⟩ := hD ξ' h; exact ⟨r', by omega, h2⟩, (hD ξ' h).2⟩) hup
  obtain ⟨F', c', pp, hX, hL⟩ := exists_localization_normalizedBlowup_of_isStable hE hN hV A I hIst
  have hk := hK A I F' c' pp hL
  obtain ⟨hpre', -, hstr⟩ := hk.2.2.2.2.2.2 N E φ hSet.1 hiso
  have hinF : ∀ ξ' r', IsStratumGenericPoint A φ ξ' r' → ξ' ∈ F'.X := fun ξ' r' h => by
    rw [hX]; exact hiso ξ' h.1 h.2.1
  have hU' : remainingStrata (withFrame A F' c' pp) (pullback A.space φ) s (insert ξ D) = remainingStrata A φ s D \ {ξ} := by
    ext ξ'
    constructor
    · rintro ⟨⟨r', h1, h2⟩, h3⟩
      exact ⟨⟨⟨r', h1, ((hstr ξ' r').1 h2).2⟩, fun h => h3 (Or.inr h)⟩, fun h => h3 (Or.inl h)⟩
    · rintro ⟨⟨⟨r', h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨r', h1, (hstr ξ' r').2 ⟨hinF ξ' r' h2, h2⟩⟩, ?_⟩
      rintro (h | h)
      exacts [h4 h, h3 h]
  have hξU : ξ ∈ remainingStrata A φ s D := ⟨⟨r, hsr, hξ⟩, hξD⟩
  have hlt : (remainingStrata (withFrame A F' c' pp) (pullback A.space φ) s (insert ξ D)).ncard < n := by
    rw [hU', Set.ncard_sdiff_singleton_of_mem hξU]; omega
  refine sncAboveRank_of_sncAboveRank_withFrame hK hM A φ I E s hSet.1 hiso F' c' pp hL hX
    (ih _ hlt (withFrame A F' c' pp) (pullback A.space φ) N (fun l => pullback A.space (E l)) m s (insert ξ D) ?_ rfl)
  refine ⟨⟨hpre', fun R hR => ⟨(hk.2.2.1 φ ⟨hSet.1.phi, fun R hR => (hSet.2 R hR).1⟩).2 R hR,
    fun l => (hk.2.2.1 (E l) ⟨hSet.1.st l, fun R hR => (hSet.2 R hR).2 l⟩).2 R hR⟩⟩,
    (hk.1 m s hcod hsm).1, (hk.1 m s hcod hsm).2, hDf.insert ξ, ?_⟩
  intro ξ' hmem
  have hst : ∃ r', s < r' ∧ IsStratumGenericPoint A φ ξ' r' := by
    rcases hmem with h | h
    · rw [h]; exact ⟨r, hsr, hξ⟩
    · exact (hD ξ' h).1
  obtain ⟨r', h1, h2⟩ := hst
  refine ⟨⟨r', h1, (hstr ξ' r').2 ⟨hinF ξ' r' h2, h2⟩⟩, fun R hR hle => ?_⟩
  have hR' : R ∈ normalizedBlowup A.space I := by rw [← hX]; exact hR
  exact (isSimpleNormalCrossingsAt_congr (hk.2.2.2.1 R hR)).2 (hSnc ξ' hmem R hR' hle)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction
universe u

theorem existsStableIdealSncAboveRank_of_insertedStratum {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hS : ExistsStableIdealSncAlongInsertedStratum k) (hF : StrataFiniteness k)
    (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (hO : StableUnderIdealOps k) (hE : ExistsLocalization k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) : ExistsStableIdealSncAboveRank k := by
  intro A φ m s hφ hsnc hcod hsm
  obtain ⟨⟨N, E, hP⟩, -⟩ := hF A φ hφ hsnc
  have hmem : ∀ J ∈ φ :: List.ofFn E, J = φ ∨ ∃ l, J = E l := by
    intro J hJ
    rcases List.mem_cons.1 hJ with h | h
    · exact Or.inl h
    · obtain ⟨l, hl⟩ := List.mem_ofFn.1 h
      exact Or.inr ⟨l, hl.symm⟩
  have hst : ∀ J ∈ φ :: List.ofFn E, A.IsStable J := by
    intro J hJ
    rcases hmem J hJ with h | ⟨l, h⟩
    · rw [h]; exact hφ
    · rw [h]; exact hP.st l
  have hI0 : A.IsStable ((List.ofFn E).foldr mulIdeal φ) := isStable_foldr_mulIdeal hO A hst
  have hiso0 : IsIsoOffLocus A φ ((List.ofFn E).foldr mulIdeal φ) := by
    intro R hR h1
    refine (hN.of_princ A.F.var hI0.1.1 hR).2 (isPrincipalAt_foldr_mulIdeal ?_)
    intro J hJ
    have hat := hI.at_pt (isOpenIn_self hV A.F.var) (hst J hJ).1.1 hR
    rcases hmem J hJ with h | ⟨l, h⟩
    · rw [h] at hat ⊢; exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 h1⟩
    · rw [h] at hat ⊢
      obtain ⟨C, α, -, hα, hout⟩ := hP.loc R hR h1
      by_cases hl : l ∈ Set.range α
      · obtain ⟨i, rfl⟩ := hl; exact ⟨_, hα i⟩
      · exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 (hout l hl)⟩
  obtain ⟨F', c', pp, hX, hL⟩ := exists_localization_normalizedBlowup_of_isStable hE hN hV A _ hI0
  have hk := hK A _ F' c' pp hL
  have hpre := (hk.2.2.2.2.2.2 N E φ hP hiso0).1
  have hpr : ∀ R ∈ F'.X, ∀ J ∈ φ :: List.ofFn E, IsPrincipalAt (pullback A.space J) R := by
    intro R hR
    rw [hX] at hR
    have hv := hN.var A.F.var hI0.1.1
    obtain ⟨g, hg⟩ := hv.2.2.1 R hR
    have hloc : BirationalSubalgebras.IsLocalSubalgebra R := by
      obtain ⟨B, -, hB2, -⟩ := hV.pt hv.1 hR
      exact (hB.spec_iff.1 hB2).1
    obtain ⟨R0, hR0, j, hj, hj0, -, -, -, hdom⟩ := hR
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hj' : j ∈ pullback A.space ((List.ofFn E).foldr mulIdeal φ) R := Submodule.subset_span ⟨R0, hR0, hdom, hj⟩
      rw [hg] at hj'
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hj'
      exact hj0 (by rw [← ht, smul_zero])
    exact isPrincipalAt_pullback_of_foldr_mulIdeal hB hI A.F.var hloc ⟨R0, hR0, hdom⟩ g hg0 hg
  have hinv : SncStrataInvariant (withFrame A F' c' pp) (pullback A.space φ) (fun l => pullback A.space (E l)) m s ∅ :=
    ⟨⟨hpre, fun R hR => ⟨hpr R hR φ List.mem_cons_self,
      fun l => hpr R hR (E l) (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨l, rfl⟩))⟩⟩,
      (hk.1 m s hcod hsm).1, (hk.1 m s hcod hsm).2, Set.finite_empty, fun _ h => h.elim⟩
  exact sncAboveRank_of_sncAboveRank_withFrame hK hM A φ _ E s hP hiso0 F' c' pp hL hX
    (sncAboveRank_of_sncStrataInvariant hS hF hK hM hO hE hN hV hI _ (withFrame A F' c' pp) (pullback A.space φ) N (fun l => pullback A.space (E l)) m s ∅ hinv rfl)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
