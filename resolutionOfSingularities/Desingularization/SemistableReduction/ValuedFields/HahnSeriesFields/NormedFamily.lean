import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.HahnSeriesField
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GaloisExtensionSystem
open Set

namespace Desingularization.SemistableReduction.RegularModels.GeometricFields

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def IsGaussNorm {E : Type*} [NormedField E] [Algebra k E] {N : ℕ} (Q : K →ₐ[k] E) (a : Fin N → E) :
    Prop :=
  (∀ j, ‖a j‖ ≤ 1) ∧ ∀ (f : MvPolynomial (Fin N) K) m,
    ‖Q (f.coeff m)‖ ≤ ‖MvPolynomial.eval₂ (Q : K →+* E) a f‖

structure NormedFamily (k : Type*) {K : Type*} (E : Type*) [Field k] [Field K] [Algebra k K] [NormedField E]
    [Algebra k E] (v : AbsoluteValue K ℝ) (N : ℕ) where
  ι : K →ₐ[k] E
  a : Fin N → E
  Φ : E ≃ₐ[k] E
  norm_ι : ∀ f, ‖ι f‖ = v f
  gauss : IsGaussNorm ι a
  dense : Dense (IntermediateField.adjoin k (range ι ∪ range a) : Set E)
  norm_Φ : ∀ x, ‖Φ x‖ = ‖x‖
  Φ_a : ∀ j, Φ (a j) = a j

variable (k) (κ : Type*) [Field κ] [Algebra k κ] (v : AbsoluteValue K ℝ)

def IntegerLattice : Set (K →ₐ[k] HahnSeriesField κ) := {Q | ∀ f, ‖Q f‖ = v f}

def ClosureSet : Type _ := {y : Closure k K (HahnSeriesField κ) // ∃ Q ∈ IntegerLattice k κ v, y = closure Q}

noncomputable instance instMulActionIsIsometricClosureSet :
    MulAction (IsIsometric k (HahnSeriesField κ)) (ClosureSet k κ v) where
  smul g y := ⟨g • y.1, by
    obtain ⟨Q, hQ, e⟩ := y.2
    exact ⟨((g : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) : HahnSeriesField κ →ₐ[k] HahnSeriesField κ).comp Q,
      fun f => (IsIsometric.norm_apply g (Q f)).trans (hQ f), by rw [e]; rfl⟩⟩
  one_smul := fun y => Subtype.ext (one_smul (IsIsometric k (HahnSeriesField κ)) y.1)
  mul_smul := fun a b y => Subtype.ext (mul_smul a b y.1)

def gradedSetoid : Setoid (IntegerLattice k κ v) where
  r P Q := HasSameGradedImage P.1 Q.1
  iseqv := ⟨fun P => HasSameGradedImage.refl P.1, HasSameGradedImage.symm, HasSameGradedImage.trans⟩

def distinguishedElement : Type _ := Quotient (gradedSetoid k κ v)

noncomputable instance instMulActionIsIsometricDistinguishedElement :
    MulAction (IsIsometric k (HahnSeriesField κ)) (distinguishedElement k κ v) where
  smul g := Quotient.map
    (fun Q => ⟨((g : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) : HahnSeriesField κ →ₐ[k] HahnSeriesField κ).comp Q.1,
      fun f => (IsIsometric.norm_apply g (Q.1 f)).trans (Q.2 f)⟩) (fun _ _ h => HasSameGradedImage.comp h g)
  one_smul := fun y => Quotient.inductionOn y fun _ => rfl
  mul_smul := fun _ _ y => Quotient.inductionOn y fun _ => rfl

end
end Desingularization.SemistableReduction.RegularModels.GeometricFields
