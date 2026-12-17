import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.StratumResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularityOfPartialPrincipalization
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable [Desingularization.LogResolution.FFiniteCharPos k]
theorem exists_stableIdeal_snc_of_partialPrincipalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hSO : StableUnderIdealOps k) (hLE : ExistsLocalization k)
    (hLF : LocalizationProperties k) (hUS : SncWhereRadiusIsUnitPreserved k) (hLK : LocalizationPreservesProperties k) (hLS : StratumResolutionOfCodimZero k)
    (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (r m s : ℕ) (hset : IsPrincipalBoundaryComponentIdeals A φ E) (hl : DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ)
    (hcod : A.HasCodimLE m) (hsm : A.ResolvedForSmaller m s) (hsr : s < r) (hne : ξ ≠ ⊤) (hsst : IsStrictlyStable A.c (closureIdeal ξ)) (α : Fin r → Fin N)
    (hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → (∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ¬ R ≤ ξ') →
      TransverseCutWithBoundaryIdeals A.F.π ξ R (fun i => E (α i)) 0)
    (hdeep : ∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ξ' ∈ l)
    {I₂ : IdealSheaf k A.K} {F₂ : TorusVarietyWithBoundary k A.K A.j} {c₂ : PresentationChain F₂ F₂.X} {pp₂ : BoundaryIdealPrincipal F₂} (hS : PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂) :
    ∃ (FP : TorusVarietyWithBoundary k A.K A.j) (cP : PresentationChain FP FP.X) (ppP : BoundaryIdealPrincipal FP) (J : IdealSheaf k A.K),
      FP.X = {R ∈ F₂.X | pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R} ∧ BallAppending.IsLocalization F₂ FP c₂ cP unitIdeal ∧
      (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP).IsStable J ∧ (∀ R ∈ FP.X, (1 : A.K) ∈ pullback A.space φ R → (1 : A.K) ∈ J R) ∧
      (∀ R ∈ normalizedBlowup FP.X J, R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R) ∧
      ∀ R ∈ FP.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsMonomialIdeal F₂.π J R := by
  have hX := A.F.var
  have hW := F₂.var
  have hσ : A.IsStable (prodClosureIdeals l) := isStable_prodClosureIdeals hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hkp := hLK A I₂ F₂ c₂ pp₂ hS.loc
  have hσ₂ : (withFrame A F₂ c₂ pp₂).IsStable (pullback A.space (prodClosureIdeals l)) := hkp.2.1 _ hσ
  have hφ₂ : (withFrame A F₂ c₂ pp₂).IsStable (pullback A.space φ) := hkp.2.1 _ hφ
  have hσ₂I : IsCoherentIdeal F₂.X (pullback A.space (prodClosureIdeals l)) := hσ₂.1.1
  have hφ₂I : IsCoherentIdeal F₂.X (pullback A.space φ) := hφ₂.1.1
  have hφ₂P : IsStablePrincipal (withFrame A F₂ c₂ pp₂) (pullback A.space φ) := hkp.2.2.1 _ ⟨hφ, fun R hR => (hset.2 R hR).1⟩
  have hpre := hkp.2.2.2.2.2.2 N E φ hset.1 hS.iso
  have hleo := hI.le_open (isOpenIn_self hV hW) hφ₂I hσ₂I
  have hone : normalizedBlowup F₂.X unitIdeal = F₂.X := normalizedBlowup_unitIdeal hB hV hI hN hW F₂.idl
  have hξ₂ := hS.xi
  obtain ⟨FP, cP, hXP, hlocP, ppP⟩ := hLE (withFrame A F₂ c₂ pp₂) unitIdeal {R ∈ F₂.X | pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R}
    (isStable_unitIdeal hSO _) (by show IsOpenIn _ (normalizedBlowup F₂.X unitIdeal); rw [hone]; exact hleo.1) ⟨ξ, hξ₂⟩
    (hleo.2 F₂.G F₂.inv hφ₂.1.2.1 hσ₂.1.2.1)
  have hkpP := hLK (withFrame A F₂ c₂ pp₂) unitIdeal FP cP ppP hlocP
  have hRP : ∀ R ∈ FP.X, R ∈ F₂.X ∧ pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R := fun R h => by rw [hXP] at h; exact h
  have pself : ∀ J₂ : IdealSheaf k A.K, IsCoherentIdeal F₂.X J₂ → ∀ R ∈ FP.X, pullback F₂.X J₂ R = J₂ R :=
    fun J₂ hJ₂ R h => hI.pull_self hW hJ₂ (hRP R h).1
  have piP : ∀ R ∈ FP.X, FP.π R = F₂.π R := fun R h => by
    rw [hlocP.π_eq R h]; exact hI.pull_self hW F₂.idl (hRP R h).1
  have pi₂ : ∀ R ∈ F₂.X, F₂.π R = A.boundaryIdeal R := hkp.2.2.2.1
  have hunit₂ : ∀ R ∈ F₂.X, (1 : A.K) ∈ pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R := hpre.2.1
  have hξP : ξ ∈ FP.X := by rw [hXP]; exact hξ₂
  have hcodP := hkpP.1 m s (hkp.1 m s hcod hsm).1 (hkp.1 m s hcod hsm).2
  have hsh : StratumHypotheses (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP) ξ r 0 (fun i => pullback F₂.X (pullback A.space (E (α i))))
      (pullback F₂.X (pullback A.space φ)) (pullback F₂.X (pullback A.space (prodClosureIdeals l))) := by
    refine ⟨hξP, hne, hkpP.2.2.2.2.2.1 ξ hξ₂.1 hξP (hkp.2.2.2.2.2.1 ξ hξ hξ₂.1 hsst), hkpP.2.2.1 _ hφ₂P,
      ?_, ⟨hkpP.2.1 _ hσ₂, fun R hR => ?_⟩, fun R hR => ?_,
      fun i => hkpP.2.2.1 _ (hkp.2.2.1 _ ⟨hset.1.st (α i), fun R hR => (hset.2 R hR).2 (α i)⟩),
      ?_, Or.inl rfl, ?_, hUS.2 _ FP cP ppP hS.usnc hlocP⟩
    · rw [pself _ hφ₂I ξ hξP]; exact (hunit₂ ξ hξ₂.1).2 ⟨hξ, hξφ⟩
    · obtain ⟨g, hg⟩ := hS.princ R (hRP R hR).1
      exact ⟨g, by rw [pself _ hσ₂I R hR, ← addIdeal_eq_left (hRP R hR).2 (spanIn_pullback _ _ _), hg]⟩
    · rw [pself _ hφ₂I R hR, pself _ hσ₂I R hR]; exact (hRP R hR).2
    · intro R hR hle h1
      rw [pself _ hφ₂I R hR] at h1
      obtain ⟨hRX, hRφ⟩ := (hunit₂ R (hRP R hR).1).1 h1
      have hc := hcut R hRX hle hRφ fun ξ' r' hr hst hle' =>
        hS.pullbackNotSubsetProdClosure R (hRP R hR).1 ξ' (hdeep ξ' r' hr hst) hle' (hRP R hR).2
      refine transverseCutWithBoundaryIdeals_congr ?_ (fun i => ?_) hc
      · show FP.π R = A.F.π R
        rw [piP R hR, pi₂ R (hRP R hR).1, boundaryIdeal_eq_frame_boundaryIdeal hI A hRX]
      · have hEi : IsCoherentIdeal F₂.X (pullback A.space (E (α i))) := (hkp.2.1 _ (hset.1.st (α i))).1.1
        show pullback F₂.X (pullback A.space (E (α i))) R = E (α i) R
        rw [pself _ hEi R hR, hI.pull_self hX (hset.1.st (α i)).1.1 hRX]
    · intro R hR h1
      rw [pself _ hσ₂I R hR] at h1
      refine ⟨isSimpleNormalCrossingsAt_congr ?_ (hS.sncOfPullbackProper R (hRP R hR).1 h1), rfl⟩
      show FP.π R = A.boundaryIdeal R
      rw [piP R hR, pi₂ R (hRP R hR).1]
  obtain ⟨J, hJ, hJ1, hJsnc, hJmono⟩ := hLS (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP) ξ r 0 m s _ _ _ hsh rfl hcodP.1 hcodP.2
  refine ⟨FP, cP, ppP, J, hXP, hlocP, hJ, ?_, ?_, ?_⟩
  · intro R hR h1; exact hJ1 R hR (by rw [pself _ hφ₂I R hR]; exact h1)
  · intro R hR hle
    have hvP := hN.var FP.var hJ.1.1
    have hRl : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hvP.1 hR
    obtain ⟨R₂, hR₂, hd⟩ := hvP.2.1.1 R hR
    have e1 : pullback FP.X FP.π R = pullback F₂.X F₂.π R :=
      ((hLF (withFrame A F₂ c₂ pp₂) unitIdeal FP cP hlocP).2.2.2.1 R hRl ⟨R₂, hR₂, hd⟩).1
    have e2 : pullback F₂.X F₂.π R = A.boundaryIdeal R :=
      ((hLF A I₂ F₂ c₂ hS.loc).2.2.2.1 R hRl ⟨R₂, (hRP R₂ hR₂).1, hd⟩).1
    exact isSimpleNormalCrossingsAt_congr (e1.trans e2).symm (hJsnc R hR hle)
  · intro R hR hsub
    have h := hJmono R hR (by rw [pself _ hσ₂I R hR, pself _ hφ₂I R hR]; exact hsub)
    exact isMonomialIdeal_congr (piP R hR).symm rfl h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
universe u

theorem existsStableIdealSncAlongInsertedStratum {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) (hIc : IntegralClosureProperties k) (hG : GradedSubalgebraProperties k) (hSO : StableUnderIdealOps k) (hStrictlyStableIdeal : StrictlyStableIdealProperties k) (hLE : BallAppending.ExistsLocalization k)
    (hLF : BallAppending.LocalizationProperties k) (hLK : LocalizationPreservesProperties k) (hModelIsBlowupOfFrame : ModelIsBlowupOfFrame k) (hCS : ExtendFromInvariantOpenIsStable k) (hMonomialIdeal : MonomialIdealProperties k) (hLR : LogResolutionOfLogRegularLocus k)
    (hUS : SncWhereRadiusIsUnitPreserved k) (hStratumClosureProperties : StratumClosureProperties k) (hLS : StratumResolutionOfCodimZero k) : ExistsStableIdealSncAlongInsertedStratum k := by
  intro A φ N E D ξ r m s hset hcod hsm hstrat hsr hD hDh hdeep
  by_cases hcase : ∃ ξ' ∈ D, ξ ≤ ξ'
  · have hone := normalizedBlowup_unitIdeal hB hV hI hN A.F.var A.F.idl
    refine ⟨unitIdeal, isStable_unitIdeal hSO A, fun R hR _ => by rw [hone]; exact hR, ?_⟩
    intro ξ'' hξ'' R hR hle
    rw [hone] at hR
    obtain ⟨ξ', hξ'D, hle'⟩ : ∃ ξ' ∈ D, R ≤ ξ' := by
      rcases Set.mem_insert_iff.1 hξ'' with rfl | h
      · obtain ⟨ξ', h1, h2⟩ := hcase; exact ⟨ξ', h1, hle.trans h2⟩
      · exact ⟨ξ'', h, hle⟩
    exact isSimpleNormalCrossingsAt_congr (boundaryIdeal_eq_frame_boundaryIdeal hI A hR) ((hDh ξ' hξ'D).2 R hR hle')
  push Not at hcase
  have hmem : ∀ ξ', ξ' ∈ hD.toFinset.toList ↔ ξ' ∈ D := by simp
  have hr0 : 0 < r := by omega
  obtain ⟨hne, hsst, -, -, α, hcut⟩ := hStratumClosureProperties A φ N E ξ r hset.1 hstrat hr0
  have hl : DeeperStrataConditions A φ hD.toFinset.toList := by
    intro ξ' h
    rw [hmem] at h
    obtain ⟨⟨r', hr', hst'⟩, hsnc⟩ := hDh ξ' h
    obtain ⟨-, -, hcl, hmono, -⟩ := hStratumClosureProperties A φ N E ξ' r' hset.1 hst' hr'
    exact ⟨hst'.1, hst'.2.1, hcl, hmono, hsnc⟩
  have hξ := hstrat.1
  have hξφ := hstrat.2.1
  obtain ⟨I₂, F₂, c₂, pp₂, hS⟩ := exists_partialPrincipalization hB hV hI hN hN2 hSO hMonomialIdeal hLR hLE hUS hLK A φ E _ ξ hset hl hξ hξφ
    fun ξ' h => hcase ξ' ((hmem ξ').1 h)
  obtain ⟨FP, cP, ppP, J, hXP, hlocP, hJ, hJ1, hJsnc, hJmono⟩ := exists_stableIdeal_snc_of_partialPrincipalization hB hV hI hN hSO hLE hLF hUS hLK hLS
    A φ E _ ξ r m s hset hl hξ hξφ hcod hsm hsr hne hsst α hcut (fun ξ' r' h1 h2 => (hmem ξ').2 (hdeep ξ' r' h1 h2)) hS
  obtain ⟨Jb, hJb, hJb1, hJbgood⟩ := exists_stableIdeal_isLogRegular_of_partialPrincipalization hB hV hI hN hIc hG hSO hStrictlyStableIdeal hMonomialIdeal hCS hLF hLK A φ E _ ξ hset hl hξ hξφ hS
    hXP hlocP hJ hJ1 hJsnc hJmono
  obtain ⟨⟨I₃, hI₃, hI₃eq⟩, -⟩ := hModelIsBlowupOfFrame A I₂ F₂ c₂ hS.loc hS.X_eq Jb hJb
  obtain ⟨I, hIst, hover, hres, hkeep, -⟩ := hLR A I₃ hI₃
  have hW := F₂.var
  refine ⟨I, hIst, ?_, ?_⟩
  · intro R hR h1
    have hR₂ : R ∈ F₂.X := by rw [hS.X_eq]; exact hS.iso R hR h1
    have h1φ : (1 : A.K) ∈ pullback A.space φ R := by rw [hI.pull_self A.F.var hset.1.phi.1.1 hR]; exact h1
    have hR₃ : R ∈ normalizedBlowup F₂.X Jb := (hN.of_princ hW hJb.1.1 hR₂).2
      ⟨1, eq_spanIn_one_of_one_mem (subset_of_isCoherentIdeal hI hV hW hJb.1.1 hR₂) (spanIn_eq_of_isCoherentIdeal hI hV hW hJb.1.1 hR₂) (hJb1 R hR₂ h1φ)⟩
    rw [← hI₃eq] at hR₃
    exact hkeep R hR₃ (isSimpleNormalCrossingsAt_congr (boundaryIdeal_eq_frame_boundaryIdeal hI A hR) (isSimpleNormalCrossingsAt_of_one_mem hset.1 hR h1))
  · intro ξ'' hξ'' R hR hle
    obtain ⟨R₃, hR₃, hd⟩ := hover R hR
    have hR₃' : R₃ ∈ normalizedBlowup F₂.X Jb := by rw [← hI₃eq]; exact hR₃
    have hor : ξ'' = ξ ∨ ξ'' ∈ hD.toFinset.toList := by
      rcases Set.mem_insert_iff.1 hξ'' with h | h
      · exact Or.inl h
      · exact Or.inr ((hmem _).2 h)
    exact hres R hR R₃ hR₃ hd (hJbgood R₃ hR₃' ξ'' hor (hd.1.trans hle))

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
