import Desingularization.HahnEmbedding.RealHahnSeries
import Desingularization.HahnEmbedding.MoveSystem

open Set

namespace Desingularization.AbsorbingWords

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def IsGaussPoint {E : Type*} [NormedField E] [Algebra k E] {N : ℕ} (Q : K →ₐ[k] E) (a : Fin N → E) :
    Prop :=
  (∀ j, ‖a j‖ ≤ 1) ∧ ∀ (f : MvPolynomial (Fin N) K) m,
    ‖Q (f.coeff m)‖ ≤ ‖MvPolynomial.eval₂ (Q : K →+* E) a f‖

structure GaussFamily (k : Type*) {K : Type*} (E : Type*) [Field k] [Field K] [Algebra k K] [NormedField E]
    [Algebra k E] (v : AbsoluteValue K ℝ) (N : ℕ) where
  ι : K →ₐ[k] E
  a : Fin N → E
  Φ : E ≃ₐ[k] E
  norm_ι : ∀ f, ‖ι f‖ = v f
  gauss : IsGaussPoint ι a
  dense : Dense (IntermediateField.adjoin k (range ι ∪ range a) : Set E)
  norm_Φ : ∀ x, ‖Φ x‖ = ‖x‖
  Φ_a : ∀ j, Φ (a j) = a j

def GaussFamily.IsTransformedEmbedding {E F : Type*} [NormedField E] [Algebra k E] [NormedField F] [Algebra k F]
    {v : AbsoluteValue K ℝ} {N : ℕ} (T : GaussFamily k E v N) (b : Bool) (a' : Fin N → F)
    (Q Q' : K →ₐ[k] F) : Prop :=
  ∃ j : E →ₐ[k] F, (∀ x, ‖j x‖ = ‖x‖) ∧ (∀ f, j (T.ι f) = Q f) ∧ (∀ i, j (T.a i) = a' i) ∧
    ∀ f, Q' f = j ((if b then T.Φ else T.Φ.symm) (T.ι f))

variable (k) (κ : Type*) [Field κ] [Algebra k κ] (v : AbsoluteValue K ℝ)

def pointsOver : Set (K →ₐ[k] RealHahnSeries κ) := {Q | ∀ f, ‖Q f‖ = v f}

def PointClassOver : Type _ := {y : EmbeddingClass k K (RealHahnSeries κ) // ∃ Q ∈ pointsOver k κ v, y = embeddingClass Q}

noncomputable instance instMulActionIsometricAutPointClassOver :
    MulAction (isometricAut k (RealHahnSeries κ)) (PointClassOver k κ v) where
  smul g y := ⟨g • y.1, by
    obtain ⟨Q, hQ, e⟩ := y.2
    exact ⟨((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp Q,
      fun f => (isometricAut.norm_apply g (Q f)).trans (hQ f), by rw [e]; rfl⟩⟩
  one_smul := fun y => Subtype.ext (one_smul (isometricAut k (RealHahnSeries κ)) y.1)
  mul_smul := fun a b y => Subtype.ext (mul_smul a b y.1)

def sameGradedSetoid : Setoid (pointsOver k κ v) where
  r P Q := SameGraded P.1 Q.1
  iseqv := ⟨fun P => SameGraded.refl P.1, SameGraded.symm, SameGraded.trans⟩

def GradedEmbedding : Type _ := Quotient (sameGradedSetoid k κ v)

noncomputable instance instMulActionIsometricAutGradedEmbedding :
    MulAction (isometricAut k (RealHahnSeries κ)) (GradedEmbedding k κ v) where
  smul g := Quotient.map
    (fun Q => ⟨((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp Q.1,
      fun f => (isometricAut.norm_apply g (Q.1 f)).trans (Q.2 f)⟩) (fun _ _ h => SameGraded.comp h g)
  one_smul := fun y => Quotient.inductionOn y fun _ => rfl
  mul_smul := fun _ _ y => Quotient.inductionOn y fun _ => rfl

variable {k κ v}

noncomputable def mkPointClassOver (Q : K →ₐ[k] RealHahnSeries κ) (hQ : Q ∈ pointsOver k κ v) : PointClassOver k κ v := ⟨embeddingClass Q, Q, hQ, rfl⟩

def residueFieldImage (Q : K →ₐ[k] RealHahnSeries κ) : Set κ := {c | ∃ f, ‖Q f‖ ≤ 1 ∧ c = (Q f).coeff 0}

end
end Desingularization.AbsorbingWords
