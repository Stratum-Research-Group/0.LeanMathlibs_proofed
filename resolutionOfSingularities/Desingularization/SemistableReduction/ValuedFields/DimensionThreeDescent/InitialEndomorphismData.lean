import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundPresentation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}

def reducedBasePolynomial (T : AffineSemistableModels.ReductionSetting p η n 0 j) : Subfield T.K' := Subfield.comap T.K'.subtype T.P₀

def initialCompletion (T : AffineSemistableModels.ReductionSetting p η n 0 j) (z : Fin j → T.K') : Subfield T.K' :=
  (reducedBasePolynomial T ⊔ Subfield.closure (Set.range z)).topologicalClosure

structure InitialEndomorphismData (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F) (z : Fin j → T.K') where
  θ₀ : T.K'
  sep : IsSeparable (initialCompletion T z) θ₀
  B_le : Δ.Fr.B ≤ initialCompletion T z ⊔ Subfield.closure {θ₀}
  i : ℕ
  τ : Fin i → P
  τ_mem : ∀ l, τ l ∈ T.KK
  alg : ∀ h : K, IsAlgebraic ((initialCompletion T z).map T.K'.subtype ⊔ Subfield.closure (Set.range τ) : Subfield P)
    (η h)
  Y : Fin i → MvPolynomial (Fin Δ.Fr.m) T.K'
  Y_le : ∀ l β, ‖(Y l).coeff β‖ ≤ 1
  Y_ind : ∀ (G : MvPolynomial (Fin i) T.K') β, ‖G.coeff β‖ ≤
    ‖eval₂ T.K'.subtype (fun l => eval₂ T.K'.subtype
      (fun a => ∑ l', (Δ.Fr.M a l' : P) * η (F.h (Fin.cast Δ.em l'))) (Y l)) G‖

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
