import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RealHahnSeriesField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveSystemFibers

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def IsGaussPoint {E : Type*} [NormedField E] [Algebra k E] {N : ℕ} (Q : K →ₐ[k] E) (a : Fin N → E) :
    Prop :=
  (∀ j, ‖a j‖ ≤ 1) ∧ ∀ (f : MvPolynomial (Fin N) K) m,
    ‖Q (f.coeff m)‖ ≤ ‖MvPolynomial.eval₂ (Q : K →+* E) a f‖

structure GaussPointFamily (k : Type*) {K : Type*} (E : Type*) [Field k] [Field K] [Algebra k K] [NormedField E]
    [Algebra k E] (v : AbsoluteValue K ℝ) (N : ℕ) where
  ι : K →ₐ[k] E
  a : Fin N → E
  Φ : E ≃ₐ[k] E
  norm_ι : ∀ f, ‖ι f‖ = v f
  gauss : IsGaussPoint ι a
  dense : Dense (IntermediateField.adjoin k (range ι ∪ range a) : Set E)
  norm_Φ : ∀ x, ‖Φ x‖ = ‖x‖
  Φ_a : ∀ j, Φ (a j) = a j

def GaussPointFamily.IsMove {E F : Type*} [NormedField E] [Algebra k E] [NormedField F] [Algebra k F]
    {v : AbsoluteValue K ℝ} {N : ℕ} (T : GaussPointFamily k E v N) (b : Bool) (a' : Fin N → F)
    (Q Q' : K →ₐ[k] F) : Prop :=
  ∃ j : E →ₐ[k] F, (∀ x, ‖j x‖ = ‖x‖) ∧ (∀ f, j (T.ι f) = Q f) ∧ (∀ i, j (T.a i) = a' i) ∧
    ∀ f, Q' f = j ((if b then T.Φ else T.Φ.symm) (T.ι f))

variable (k) (κ : Type*) [Field κ] [Algebra k (RealHahnSeriesField κ)] (v : AbsoluteValue K ℝ)

def pointsOverValuation : Set (K →ₐ[k] RealHahnSeriesField κ) := {Q | ∀ f, ‖Q f‖ = v f}

def PointClass : Type _ := {y : NearQuotient k K (RealHahnSeriesField κ) // ∃ Q ∈ pointsOverValuation k κ v, y = toNearQuotient Q}

noncomputable instance instMulActionIsometriesPointClass :
    MulAction (isometries k (RealHahnSeriesField κ)) (PointClass k κ v) where
  smul g y := ⟨g • y.1, by
    obtain ⟨Q, hQ, e⟩ := y.2
    exact ⟨((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q,
      fun f => (isometries.norm_apply g (Q f)).trans (hQ f), by rw [e]; rfl⟩⟩
  one_smul := fun y => Subtype.ext (one_smul (isometries k (RealHahnSeriesField κ)) y.1)
  mul_smul := fun a b y => Subtype.ext (mul_smul a b y.1)

def sameGradedSetoid : Setoid (pointsOverValuation k κ v) where
  r P Q := HasSameLeadingTerms P.1 Q.1
  iseqv := ⟨fun P => HasSameLeadingTerms.refl P.1, HasSameLeadingTerms.symm, HasSameLeadingTerms.trans⟩

def GradedEmbedding : Type _ := Quotient (sameGradedSetoid k κ v)

noncomputable instance instMulActionIsometriesGradedEmbedding :
    MulAction (isometries k (RealHahnSeriesField κ)) (GradedEmbedding k κ v) where
  smul g := Quotient.map
    (fun Q => ⟨((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q.1,
      fun f => (isometries.norm_apply g (Q.1 f)).trans (Q.2 f)⟩) (fun _ _ h => HasSameLeadingTerms.comp_isometry h g)
  one_smul := fun y => Quotient.inductionOn y fun _ => rfl
  mul_smul := fun _ _ y => Quotient.inductionOn y fun _ => rfl

variable {k κ v}

noncomputable def pointClass (Q : K →ₐ[k] RealHahnSeriesField κ) (hQ : Q ∈ pointsOverValuation k κ v) : PointClass k κ v := ⟨toNearQuotient Q, Q, hQ, rfl⟩

def residueFieldImage (Q : K →ₐ[k] RealHahnSeriesField κ) : Set κ := {c | ∃ f, ‖Q f‖ ≤ 1 ∧ c = (Q f).coeff 0}

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
