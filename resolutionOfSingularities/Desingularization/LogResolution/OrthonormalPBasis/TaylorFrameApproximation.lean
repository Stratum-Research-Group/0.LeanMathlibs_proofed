import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower
import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.LogResolution.UniformizationStates.ClopenDiagonalNeighborhood
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials
variable (p : ℕ)

def ForallIsometricEmbeddingPairs {N : Type u} [NormedField N] (K : Subfield N)
    (X : ∀ (Ω : Type u) [NormedField Ω], (N →+* Ω) → (N →+* Ω) → Prop) : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (ι₁ ι₂ : N →+* Ω),
    (∀ x, ‖ι₁ x‖ = ‖x‖ ∧ ‖ι₂ x‖ = ‖x‖) → (∀ x ∈ K, ι₁ x = ι₂ x) → X Ω ι₁ ι₂

def ApproxOfEmbeddingPairInvariant : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K : Subfield N) (n : ℕ)
    (z : Fin n → K), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N)) →
    ∀ (a : N) (r r' : ℝ), 0 ≤ r → r < r' → ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ a - ι₂ a‖ ≤ r) →
      ∃ c ∈ K, ‖a - c‖ ≤ r'

def FrameApproxOfEmbeddingInvariant : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K : Subfield N) (n m : ℕ)
    (z : Fin n → K) (M : Matrix (Fin m) (Fin m) N), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N)) →
    (∀ a, M a a ∈ K ∧ M a a ≠ 0) → (∀ a l, a < l → M a l = 0) →
    ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => IsFrameDistLE (M.map ι₁) (M.map ι₂) 1) →
    ∀ ρ : ℝ, 1 < ρ → ∃ M', IsLowerTriangularOver K (fun a => M a a) M' ∧ IsFrameDistLE M' M ρ

def ExistsGaussNormFieldBoundedSeries : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] [CharP Ω p] (n : ℕ) (r : ℝ)
    (O : Subring (MvPowerSeries (Fin n) Ω)), 0 < r → r ≤ 1 → (∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) →
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (ψ : O →+* H),
      (∀ f : O, ‖ψ f‖ = ⨆ I : Fin n →₀ ℕ, ‖MvPowerSeries.coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree) ∧
      ∀ (a : Fin n → Ω) (z : Fin n → O), (∀ s, ‖a s‖ ≤ 1) →
        (∀ s, (z s : MvPowerSeries (Fin n) Ω) = MvPowerSeries.C (a s) + MvPowerSeries.X s) →
        IsAlmostOrthonormalPBasis p (fun s => ψ (z s)) (r⁻¹ ^ (n * p))

def ExistsTaylorMapOrthonormalPBasis : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (n : ℕ) (z : Fin n → E), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z →
    ∃ tay : E →+* MvPowerSeries (Fin n) E, (∀ x, MvPowerSeries.constantCoeff (tay x) = x) ∧
      (∀ s, tay (z s) = MvPowerSeries.C (z s) + MvPowerSeries.X s) ∧
      (∀ x I, ‖MvPowerSeries.coeff I (tay x)‖ ≤ ‖x‖) ∧
      ∀ (K : Subfield E), (∀ s, z s ∈ K) → (∀ x ∈ K, ∃ a : (Fin n → Fin p) → E, (∀ I, a I ∈ K) ∧
        x = ∑ I, (∏ s, z s ^ (I s : ℕ)) * a I ^ p) → ∀ x ∈ K, ∀ I, ∀ (Ω : Type u) [Field Ω]
        (ι₁ ι₂ : E →+* Ω), (∀ y ∈ K, ι₁ y = ι₂ y) →
          ι₁ (MvPowerSeries.coeff I (tay x)) = ι₂ (MvPowerSeries.coeff I (tay x))

def OrthonormalPBasisStability : Prop :=
  (∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (σ : Type) [Fintype σ]
    [DecidableEq σ] (z : σ → E), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → ∀ zb : σ → Desingularization.NonarchimedeanAnalysis.NormResidueField E,
    (∀ s, ∃ a : (NormedField.valuation (K := E)).valuationSubring, (a : E) = z s ∧
      IsLocalRing.residue _ a = zb s) → Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p zb) ∧
  (∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K K1 : Subfield N) (n : ℕ)
    (z : Fin n → K) (h : K ≤ K1), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N)) →
    (∀ x ∈ K1, IsSeparable K x) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun s => (⟨z s, h (z s).2⟩ : K1)) ∧
  (∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p]
    (K'' Kc : Subfield N) (j e : ℕ) (u : Fin j → K'') (s : Fin e → N) (z : Fin j ⊕ Fin e → Kc),
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u a : N)) s) →
    (Kc : Set N) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield N) : Set N) →
    (∀ i, (z i : N) = Sum.elim (fun a => (u a : N)) s i) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z ∧
    ∀ G : MvPolynomial (Fin e) N, (∀ I, G.coeff I ∈ K'') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖) ∧
  ∀ (C M : Type u) [NormedField C] [NormedField M] [IsUltrametricDist M] [CharP C p] (f : C →+* M)
    (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → C), (∀ x, ‖f x‖ = ‖x‖) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z →
    Desingularization.AbsorbingWords.SphericallyComplete M → (∀ x : M, x ≠ 0 → ∃ c : C, ‖x - f c‖ < ‖x‖) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun s => f (z s)

def SeparableExtensionUnramified : Prop :=
  ∀ (Kb : Type u) [NormedField Kb] [IsUltrametricDist Kb] [CompleteSpace Kb] [CharP Kb p]
    (K'' Kc : Subfield Kb) (j e : ℕ) (u : Fin j → K'') (s : Fin e → Kb) (θ₀ : Kb),
    Desingularization.AbsorbingWords.SphericallyComplete K'' →
    (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K'', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K'', y ^ p ^ e = x) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u a : Kb)) s) →
    (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) →
    IsSeparable Kc θ₀ →
    ∃ (θ : Kb) (g : Polynomial Kb), Kc ⊔ Subfield.closure {θ} = Kc ⊔ Subfield.closure {θ₀} ∧ g.Monic ∧
      (∀ i, g.coeff i ∈ K'' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1) ∧ g.eval θ = 0 ∧
      ‖(Polynomial.derivative g).eval θ‖ = 1

def ExistsLimitFrameOfSphComplete : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] (m : ℕ) (c : Fin m → M)
    (A : ℕ → Matrix (Fin m) (Fin m) M) (ρ : ℕ → ℝ), Desingularization.AbsorbingWords.SphericallyComplete M → (∀ a, c a ≠ 0) →
    (∀ n, IsLowerTriangularOver ⊤ c (A n)) → Antitone ρ → (∀ n, 1 ≤ ρ n) → (∀ r, 1 < r → ∃ n, ρ n ≤ r) →
    (∀ n n', n ≤ n' → IsFrameDistLE (A n) (A n') (ρ n)) →
    ∃ B, IsLowerTriangularOver ⊤ c B ∧ ∀ r, 1 < r → ∃ n₀, ∀ n, n₀ ≤ n → IsFrameDistLE (A n) B r

def WoundnessTransfer : Prop :=
  (∀ (E S : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField S]
    [IsUltrametricDist S] (T : E →+* S) (j e m : ℕ) (u : Fin j → E) (b : Fin e → S)
    (M : Matrix (Fin m) (Fin m) E) (I : Set (MvPolynomial (Fin m) E)), (∀ x, ‖T x‖ = ‖x‖) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (u a)) b) → (∀ a, M a a ≠ 0) →
    (∀ a l, a < l → M a l = 0) → TotalDegreeBounded I →
    (IsWound (frameReduction M I) ↔ IsWound (frameReduction (M.map T) (MvPolynomial.map T '' I)))) ∧
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (j m : ℕ) (u : Fin j → E)
    (c : Fin m → E) (M M' : Matrix (Fin m) (Fin m) E) (I : Set (MvPolynomial (Fin m) E)), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    (∀ a, c a ≠ 0) → IsLowerTriangularOver ⊤ c M → IsLowerTriangularOver ⊤ c M' → IsFrameDistLE M M' 1 → TotalDegreeBounded I →
    (IsWound (frameReduction M I) ↔ IsWound (frameReduction M' I))

end Desingularization.LogResolution.AdditivePolynomials
