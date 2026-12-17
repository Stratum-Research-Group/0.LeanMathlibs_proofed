import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ParametrizedPointLetters
import Desingularization.LogResolution.ThickLocalUniformization.LetterOfBase
import Desingularization.LogResolution.ThickLocalUniformization.SetupWithHenselValues
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GroundedLetters
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
universe u x
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ParametrizedPoints

theorem existsExtensionWithGroundedLetters : ExistsExtensionWithGroundedLetters.{u, x} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ e tay ι₀ hcard v v' hv hr hvg I N n E _ _ _ T S hc hθ hHenselPresentation i₀ j₀ R
    ρ ρi hρ hρi hρg hρig hMv M sh hBal hsh ω hχω hΦω
  classical
  haveI : CharP g p := charP_of_injective_algebraMap (algebraMap k g).injective p
  have hγ : PushedBall.IsFFiniteSubfield (algebraMap g K).fieldRange ∧ ∀ c ∈ (algebraMap g K).fieldRange, v' c ≤ 1 := by
    refine ⟨isFFiniteSubfield_fieldRange_of_taylorDatum tay, ?_⟩
    rintro _ ⟨c, rfl⟩
    have hc' := hvg c
    rw [hv] at hc'
    exact_mod_cast hc'
  by_cases hne : ∃ P₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v, HasResidueMap ι₀ P₀
  swap
  · have hY : ¬ Nonempty (PointClassOver K v ι₀) := fun ⟨y⟩ => by
      obtain ⟨Q, hQ, -, hg⟩ := y.2
      exact hne ⟨Q, hQ, hg⟩
    refine ⟨fun y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim, ⟨fun y => (hY ⟨y⟩).elim,
      fun _ y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim,
      fun _ y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim⟩, fun α _ _ _ => ?_⟩
    exact ⟨idLetter 1 _ hγ, idLetter 1 _ hγ, fun P _ _ _ => Desingularization.AbsorbingWords.SameGraded.refl P, fun P _ _ _ => Desingularization.AbsorbingWords.SameGraded.refl P,
      fun _ _ _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun P hP gP => (hne ⟨P, hP, gP⟩).elim,
      fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hcard1 := hcard
  simp only [Cardinal.lift_id] at hcard1
  have hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ := by
    have hκ : Cardinal.aleph0 < Cardinal.mk κ := (le_max_right _ _).trans_lt hcard1
    have e1 : Cardinal.mk ι₀.fieldRange ≤ Cardinal.mk K :=
      Cardinal.mk_le_of_injective (f := fun c => algebraMap g K ((AlgEquiv.ofInjectiveField ι₀).symm c))
        fun a b hab => (AlgEquiv.ofInjectiveField ι₀).symm.injective ((algebraMap g K).injective hab)
    exact not_isRkFinite_univ_of_card_lt hκ (e1.trans_lt ((le_max_left _ _).trans_lt hcard1))
  obtain ⟨St, U₀, hŨ, B', A, hPP, hcc, hG, hHV, hinv, hsemi, hsA, hl1, hl2⟩ :=
    Desingularization.LogResolution.ThickLocalUniformization.MoveChains.existsSetupWithHenselValues k g K κ p e tay ι₀ hcard v v' hv hvg I N n E T S hc hθ hHenselPresentation i₀ j₀ R ρ ρi hρ hρi
      hρg hρig hMv M sh hBal hsh hne
  obtain ⟨h, hh, hH⟩ := St.exists_extendsToOpenParameters_classMap hc hsh hinf (niceBasePoints ι₀ v)
  exact ⟨St.reducedDenominator hc, h, hh, hasPointLetters_of_existsLetterOfBase Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback.existsLetterOfBase tay hcard hv hr hc St U₀ hŨ B' A hPP hcc
    hG hHV hinv hsemi hsA hl1 hl2 h hH ω hχω hΦω⟩

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
