import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LexGrading
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GradedEtalePresentation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HomogeneousParametersOfMinimalPrimes
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open IsLocalRing

theorem exists_homogeneous_params {A Rl σ : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing Rl] [Algebra A Rl]
    [SetLike σ A] [AddSubmonoidClass σ A] {j : ℕ} (𝒜 : (Fin j → ℤ) → σ) [GradedRing 𝒜]
    (q : Ideal A) [q.IsPrime] (hq : q.IsHomogeneous 𝒜) [IsLocalization.AtPrime Rl q] [IsLocalRing Rl]
    {m : ℕ} (x : Fin m → Rl) (α : Fin m → ℕ) (hmax : Ideal.span (Set.range x) = maximalIdeal Rl)
    (hdim : ringKrullDim Rl = m) (I : Ideal A) (hI : I.IsHomogeneous 𝒜)
    (hIx : I.map (algebraMap A Rl) = Ideal.span {∏ i, x i ^ α i}) :
    ∃ (x' : Fin m → A) (dx : Fin m → Fin j → ℤ) (u : Rl), IsUnit u ∧ (∀ i, x' i ∈ 𝒜 (dx i)) ∧
      (∀ i, x' i ∈ q) ∧ Ideal.span (Set.range fun i => algebraMap A Rl (x' i)) = maximalIdeal Rl ∧
      algebraMap A Rl (∏ i, x' i ^ α i) = u * ∏ i, x i ^ α i :=
  exists_homogeneous_params_of_minimalPrimes_isHomogeneous 𝒜 q hq x α hmax hdim I hI hIx (fun _ hP => isHomogeneous_of_mem_minimalPrimes 𝒜 hI hP)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
