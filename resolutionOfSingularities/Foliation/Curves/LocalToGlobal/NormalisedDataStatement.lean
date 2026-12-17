import Foliation.Curves.LocalToGlobal.SettingAlgebraicStage
import Foliation.Curves.GlobalStep.VeryGoodPointStatements

universe u

namespace Foliation.Curves.LocalToGlobal

open Statement.CompleteModels GlobalStep Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def IsKummerNormalizedSetting (S : StrictHenselianSetting k Ω E) : Prop :=
  S.numRoots ≤ S.dim ∧ 0 < S.rootDegree ∧ (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.regularParams i ^ S.rootDegree ∈ S.localRing) ∧
  (S.kummerNormalization : Set E) =
    {h | h ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} ∧ IsIntegral S.localRing h} ∧
  (∀ i, S.regularParams i ∈ S.kummerNormalization) ∧
  (∃ _ : IsRegularLocalRing S.kummerNormalization,
    Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i} = IsLocalRing.maximalIdeal S.kummerNormalization ∧
    ringKrullDim S.kummerNormalization = S.dim) ∧
  (∀ h ∈ S.kummerNormalization, S.residueEval h ∈ S.residueField) ∧
  (∀ l, ∃ c ∈ S.functionField, ∃ a : Fin S.dim → ℤ, (∀ i : Fin S.dim, S.numRoots ≤ (i : ℕ) → a i = 0) ∧
    S.regularParams l = c * ∏ i, S.regularParams i ^ a i) ∧
  (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.divisorExponent l = 0) ∧ (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.blockPosition i = 0) ∧
  (∀ h ∈ S.kummerNormalization, S.normalizedDerivation h ∈ S.kummerNormalization) ∧
  (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ g ∈ S.kummerNormalization, S.normalizedDerivation (S.regularParams i) = S.regularParams i * g) ∧
  (¬ S.ExistsNonzeroParamResidue → ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.blockPosition l < S.blockLength l ∧
    ∀ l' : Fin S.dim, S.numRoots ≤ (l' : ℕ) → S.block l = S.block l' → S.blockPosition l = S.blockPosition l' → l = l') ∧
  (∀ l, S.connectionCoeff l ∈ S.residueField) ∧
  (¬ S.ExistsNonzeroParamResidue → ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → ∃ b : Fin S.dim → E,
    (∀ l', b l' ∈ S.kummerNormalization ∧ S.residueEval (b l') = S.connectionMatrix l l') ∧
    ∃ (g : Fin S.dim → E) (h : Fin S.dim → Fin S.dim → E), (∀ i, g i ∈ S.kummerNormalization) ∧ (∀ i j, h i j ∈ S.kummerNormalization) ∧
      S.derivParam l = (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then b l' * S.regularParams l' else 0) +
        (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * g i else 0) + ∑ i, ∑ j, S.regularParams i * S.regularParams j * h i j) ∧
  (S.ExistsNonzeroParamResidue → ∀ l, S.blockPosition l = 0) ∧
  (¬ S.ExistsNonzeroParamResidue → (∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = 0) → S.minSlope ≠ ⊤)

def ExistsKummerNormalizedSetting : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Desingularization.LogRegularModels.Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : Desingularization.LogRegularModels.IsNormalVariety W) (β : Desingularization.LogRegularModels.IdealSheaf k K) (hβ : Desingularization.LogRegularModels.IsCoherentIdeal W β),
      Desingularization.LogRegularModels.IsCosupportedIn W β (Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, IsVeryGood D (spaceOfAffineCharts AX) W w.R →
    ∀ (A₀ : Subalgebra k K) (fπ l : K),
      Desingularization.LogRegularModels.IsAffineChart A₀ → Desingularization.LogRegularModels.spec A₀ ⊆ W → (∃ R ∈ Desingularization.LogRegularModels.spec A₀, w.HasCenter R) →
      w.R ∈ Desingularization.LogRegularModels.spec A₀ → fπ ∈ A₀ → fπ ≠ 0 →
      (∀ R ∈ Desingularization.LogRegularModels.spec A₀, Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = Desingularization.LogRegularModels.spanIn R {fπ}) →
      (∀ R ∈ Desingularization.LogRegularModels.spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Desingularization.LogRegularModels.Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) →
    ∀ (Ω E : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
      (S : StrictHenselianSetting k Ω E) (ι : K →ₐ[k] E), IsSettingOverPoint w A₀ S ι →
      (∀ a : K, S.foliationDerivation (ι a) = ι (l * D a)) →
      ∃ (r' m : ℕ) (n : Fin S.dim → E) (Osharp : Subalgebra k E) (c0 : Fin S.dim → ℤ) (ps bl : Fin S.dim → ℕ)
        (al : Fin S.dim → Ω) (ρ : E → Ω) (api : Fin S.dim → ℕ),
        let S1 : StrictHenselianSetting k Ω E :=
          { S with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, blockPosition := ps, block := bl, connectionCoeff := al, residueEval := ρ }
        IsKummerNormalizedSetting S1 ∧ IsIntegrallyClosed S1.kummerNormalization ∧
        (∀ a ∈ S1.kummerNormalization, ∀ b ∈ S1.kummerNormalization, ρ (a + b) = ρ a + ρ b) ∧
        (∀ a ∈ S1.kummerNormalization, ∀ b ∈ S1.kummerNormalization, ρ (a * b) = ρ a * ρ b) ∧
        (∀ c : k, ρ (algebraMap k E c) = algebraMap k Ω c) ∧
        (∀ a ∈ S.residueField, ∃ h ∈ S1.kummerNormalization, ρ h = a) ∧
        (∀ h ∈ S1.kummerNormalization, ρ h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ S1.kummerNormalization)) ∧
        (∀ h ∈ S.localRing, ρ h = S.residueMap h) ∧

        (∀ i : Fin S.dim, (i : ℕ) < r' → 0 < api i) ∧ (∀ i : Fin S.dim, r' ≤ (i : ℕ) → api i = 0) ∧
        ι fπ / ∏ i, n i ^ api i ∈ Osharp ∧ ι fπ / ∏ i, n i ^ api i ≠ 0 ∧ (ι fπ / ∏ i, n i ^ api i)⁻¹ ∈ Osharp ∧

        (S1.NoNonzeroParamResidue → ∃ δT : Derivation k S.residueField S.residueField, ∀ h ∈ S1.kummerNormalization, ∀ x : S.residueField, (x : Ω) = ρ h →
          ρ (S1.normalizedDerivation h) = (δT x : Ω))

end Foliation.Curves.LocalToGlobal
