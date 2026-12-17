import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilies
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField GradedEmbedding PointClass pointsOverValuation sameGradedSetoid residueFieldImage pointClass
section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) (κ : Type*) [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] (v : AbsoluteValue K ℝ)

def pointsOver : Set (K →ₐ[k] OfResidueField κ) := {Q | ∀ f, ‖Q f‖ = v f}

def PointClass : Type _ := {y : NearQuotient k K (OfResidueField κ) // ∃ Q ∈ pointsOver k κ v, y = toNearQuotient Q}

noncomputable instance instMulActionIsometriesPointClass :
    MulAction (isometries k (OfResidueField κ)) (PointClass k κ v) where
  smul g y := ⟨g • y.1, by
    obtain ⟨Q, hQ, e⟩ := y.2
    exact ⟨((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q,
      fun f => (isometries.norm_apply g (Q f)).trans (hQ f), by rw [e]; rfl⟩⟩
  one_smul := fun y => Subtype.ext (one_smul (isometries k (OfResidueField κ)) y.1)
  mul_smul := fun a b y => Subtype.ext (mul_smul a b y.1)

def sameGradedSetoid : Setoid (pointsOver k κ v) where
  r P Q := HasSameLeadingTerms P.1 Q.1
  iseqv := ⟨fun P => HasSameLeadingTerms.refl P.1, HasSameLeadingTerms.symm, HasSameLeadingTerms.trans⟩

def GradedEmbedding : Type _ := Quotient (sameGradedSetoid k κ v)

noncomputable instance instMulActionIsometriesGradedEmbedding :
    MulAction (isometries k (OfResidueField κ)) (GradedEmbedding k κ v) where
  smul g := Quotient.map
    (fun Q => ⟨((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q.1,
      fun f => (isometries.norm_apply g (Q.1 f)).trans (Q.2 f)⟩) (fun _ _ h => HasSameLeadingTerms.comp_isometry h g)
  one_smul := fun y => Quotient.inductionOn y fun _ => rfl
  mul_smul := fun _ _ y => Quotient.inductionOn y fun _ => rfl

variable {k κ v}

noncomputable def toPointClass (Q : K →ₐ[k] OfResidueField κ) (hQ : Q ∈ pointsOver k κ v) : PointClass k κ v := ⟨toNearQuotient Q, Q, hQ, rfl⟩

def residueImage (Q : K →ₐ[k] OfResidueField κ) : Set κ := {c | ∃ f, ‖Q f‖ ≤ 1 ∧ c = (Q f).coeff 0}

end
end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
