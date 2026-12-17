import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {m : ℕ}
def IsLowerUnitriangular {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) : Prop :=
  (∀ a, g a a = 1) ∧ ∀ a l, a < l → g a l = 0
noncomputable def linearSubst {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R := aeval fun a => ∑ l, C (g a l) * X l
noncomputable def spanMap {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ)) :
    Submodule R (MvPolynomial (Fin m) R) := Submodule.span R (map φ '' J)
def MemUnitriangularStabilizer {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) R) : Prop := IsLowerUnitriangular g ∧ ∀ G ∈ spanMap φ J, linearSubst g G ∈ spanMap φ J
def IsWound {κ : Type u} [Field κ] (J : Set (MvPolynomial (Fin m) κ)) : Prop :=
  ∀ γ : Matrix (Fin m) (Fin m) (Polynomial (SeparableClosure κ)),
    MemUnitriangularStabilizer (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J γ →
    γ.map (fun f => f.coeff 0) = 1 → γ = 1
def TotalDegreeBounded {κ : Type u} [CommRing κ] (J : Set (MvPolynomial (Fin m) κ)) : Prop :=
  ∃ N, ∀ G ∈ J, G.totalDegree ≤ N
variable {E : Type u} [NormedField E]
def frameReduction [IsUltrametricDist E] (M : Matrix (Fin m) (Fin m) E) (I : Set (MvPolynomial (Fin m) E)) :
    Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) :=
  {Gb | ∃ G : MvPolynomial (Fin m) E, linearSubst M G ∈ Submodule.span E I ∧
    Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin m) E) Gb}
def IsFrameDistLE (M₁ M₂ : Matrix (Fin m) (Fin m) E) (ρ : ℝ) : Prop :=
  ∀ a l, ‖(M₁ * M₂⁻¹) a l‖ ≤ ρ ∧ ‖(M₂ * M₁⁻¹) a l‖ ≤ ρ
def IsLowerTriangularOver (K : Subfield E) (c : Fin m → E) (M : Matrix (Fin m) (Fin m) E) : Prop :=
  (∀ a, M a a = c a) ∧ (∀ a l, a < l → M a l = 0) ∧ ∀ a l, M a l ∈ K
def IsAlmostOrthonormalPBasis (p : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (u : σ → E) (ρ : ℝ) : Prop :=
  (∀ s, ‖u s‖ ≤ 1) ∧ (∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p) ∧
    ∀ (a : (σ → Fin p) → E) J, ‖a J‖ ^ p ≤ ρ * ‖∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p‖
end

structure PerfectPBasisTriangularFrame (p : ℕ) (E : Type u) [NormedField E] where
  P : Subfield E
  perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x
  onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P, ‖x‖ = ρ
  j : ℕ
  u : Fin j → E
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u
  B : Subfield E
  m : ℕ
  M : Matrix (Fin m) (Fin m) E
  diag : ∀ a, M a a ∈ P ∧ M a a ≠ 0
  tri : ∀ a l, a < l → M a l = 0
  I : Set (MvPolynomial (Fin m) E)
  rat : ∀ G ∈ I, ∀ α, G.coeff α ∈ B
  deg : TotalDegreeBounded I

variable (p : ℕ)
def IsPBasis {κ : Type u} [Field κ] {σ : Type} [Fintype σ] [DecidableEq σ] (u : σ → κ) : Prop :=
  ∀ x : κ, ∃! a : (σ → Fin p) → κ, x = ∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p

def WoundnessInvariance : Prop :=
  ∀ (κ κ' : Type u) [Field κ] [Field κ'] [CharP κ p] (φ : κ →+* κ') (j e m : ℕ) (u : Fin j → κ)
    (b : Fin e → κ') (J : Set (MvPolynomial (Fin m) κ)), IsPBasis p u →
    IsPBasis p (Sum.elim (fun s => φ (u s)) b) → TotalDegreeBounded J → (IsWound J ↔ IsWound (map φ '' J)) ∧
    ∀ g : Matrix (Fin m) (Fin m) κ, IsLowerUnitriangular g → (IsWound J ↔ IsWound (linearSubst g '' J))

noncomputable def additiveSystemEval {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R) {N c : ℕ}
    (d : Fin N → ℕ) (α : Fin N → ℕ → Fin c → κ) (x : Fin N → R) (b : Fin c) : R :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1), φ (α l i b) * x l ^ p ^ i

def UnitriangularTransportIntegral : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j m : ℕ) (u : Fin j → κ) (J : Set (MvPolynomial (Fin m) κ)),
    IsPBasis p u → TotalDegreeBounded J → IsWound J →
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E], (∀ ρ : ℝ, 0 ≤ ρ → ∃ x : E, ‖x‖ = ρ ∧
      ∀ e : ℕ, ∃ y, y ^ p ^ e = x) →
  ∀ (φ₁ φ₂ : κ →+* E) (e : ℕ) (b : Fin e → E), (∀ x, x ≠ 0 → ‖φ₁ x‖ = 1 ∧ ‖φ₂ x‖ = 1) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => φ₁ (u s)) b) →
  ∀ τ : Matrix (Fin m) (Fin m) E, IsLowerUnitriangular τ → (spanMap φ₁ J).map (linearSubst τ).toLinearMap = spanMap φ₂ J →
    ∀ a l, ‖τ a l‖ ≤ 1

def RescaledUltralimitExists : Prop :=
  ∀ (H : ℕ → Type u) [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)] (t : ℕ → ℝ)
    (U : Ultrafilter ℕ), (∀ n, 0 < t n) →
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (R : Subring (∀ n, H n))
      (π : R →+* K), Function.Surjective π ∧
      (∀ x, x ∈ R ↔ ∃ C : ℝ, ∀ n, ‖x n‖ ≤ Real.exp (C * t n)) ∧
      ∀ x : R, Filter.Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (nhds ‖π x‖)

def PerfectPBasisTriangularFrame.MatrixStableUnderIsometries {p : ℕ} {E : Type u} [NormedField E] (F : PerfectPBasisTriangularFrame p E) (e : ℕ) : Prop :=
  ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ x, x ∈ F.B ∨ x ∈ F.P → T₁ x = T₂ x) → 0 ≤ μ →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

def WindowOfWound : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (F : PerfectPBasisTriangularFrame p E),
    IsWound (frameReduction F.M F.I) → ∀ e, F.MatrixStableUnderIsometries e

def TensorNormFromFiniteSeparable : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (F : PerfectPBasisTriangularFrame p E) (T : E →+* Kb) (Kc : Subfield Kb)
    (e n : ℕ) (b : Fin e → Kb) (z : Fin n → Kc), F.MatrixStableUnderIsometries e → (∀ x, ‖T x‖ = ‖x‖) →
    IsClosed (Kc : Set Kb) → (∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ Kc) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : Kb)) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => T (F.u s)) b) →
    ∃ (θ : Kb) (K1 : Subfield Kb), IsSeparable Kc θ ∧ K1 = Kc ⊔ Subfield.closure {θ} ∧
      ∀ ρ : ℝ, 1 < ρ → ∃ M', IsLowerTriangularOver K1 (fun a => T (F.M a a)) M' ∧ IsFrameDistLE M' (F.M.map T) ρ

def ExistsAmalgamationOrthoPBasis : Prop :=
  ∀ (K M N : Type u) [NormedField K] [NormedField M] [NormedField N] [IsUltrametricDist M]
    [IsUltrametricDist N] [CharP K p] (f : K →+* M) (g : K →+* N) (n : ℕ) (z : Fin n → K),
    (∀ x, ‖f x‖ = ‖x‖ ∧ ‖g x‖ = ‖x‖) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => f (z s)) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => g (z s)) →
    ∃ (S : Type u) (_ : NormedField S) (_ : IsUltrametricDist S) (_ : CompleteSpace S)
      (f' : M →+* S) (g' : N →+* S), (∀ x, ‖f' x‖ = ‖x‖) ∧ (∀ x, ‖g' x‖ = ‖x‖) ∧
      f'.comp f = g'.comp g ∧ Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun s => f' (f (z s))

def DistLtOneOfAdditiveSystem {M : Type u} [NormedField M] (K1 : Subfield M) : Prop :=
  ∀ (N c : ℕ) (d : Fin N → ℕ) (α : Fin N → ℕ → Fin c → M), (∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1) →
    (∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, α l (d l) b * x l ^ p ^ d l‖) →
    ∀ ξ : Fin N → M, (∀ l, distToSubfield (ξ l) K1 ≤ 1) →
      (∀ b, distToSubfield (additiveSystemEval p (RingHom.id M) d α ξ b) K1 < 1) → ∀ l, distToSubfield (ξ l) K1 < 1

def WoundFrameDescentImmediate : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p] (F : PerfectPBasisTriangularFrame p M)
    (K1 : Subfield M) (z : Fin F.j → K1), IsClosed (K1 : Set M) → F.P ≤ K1 → F.B ≤ K1 →
    (∀ s, (z s : M) = F.u s) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → (∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) →
    DistLtOneOfAdditiveSystem p K1 → IsWound (frameReduction F.M F.I) →
    (∀ ρ : ℝ, 1 < ρ → ∃ M', IsLowerTriangularOver K1 (fun a => F.M a a) M' ∧ IsFrameDistLE M' F.M ρ) →
    ∃ M', IsLowerTriangularOver K1 (fun a => F.M a a) M' ∧ IsFrameDistLE M' F.M 1

def ExistsUnramifiedFrameOfWound : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (F : PerfectPBasisTriangularFrame p E) (T : E →+* Kb) (K'' Kc : Subfield Kb)
    (j e e' : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (b : Fin e' → Kb) (θ₀ : Kb),
    IsWound (frameReduction F.M F.I) → (∀ x, ‖T x‖ = ‖x‖) → Desingularization.AbsorbingWords.SphericallyComplete K'' → (∀ x ∈ F.P, T x ∈ K'') →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u'' → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u'' a : Kb)) s) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (F.u a)) b) →
    (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) →
    IsSeparable Kc θ₀ → (∀ x ∈ F.B, T x ∈ Kc ⊔ Subfield.closure {θ₀}) →
    ∃ (θ : Kb) (g : Polynomial Kc) (K1 : Subfield Kb), K1 = Kc ⊔ Subfield.closure {θ} ∧ θ₀ ∈ K1 ∧
      g.Monic ∧ (∀ i, ‖g.coeff i‖ ≤ 1) ∧ Polynomial.aeval θ g = 0 ∧
      ‖Polynomial.aeval θ (Polynomial.derivative g)‖ = 1 ∧
      ∃ M', IsLowerTriangularOver K1 (fun a => T (F.M a a)) M' ∧ IsFrameDistLE M' (F.M.map T) 1

def ExistsOneParameterSubgroupOfInfiniteUnitriangular : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] (N : ℕ) (Γ : Submonoid (Matrix (Fin N) (Fin N) κ)),
    (∀ g ∈ Γ, IsLowerUnitriangular g) → (Γ : Set (Matrix (Fin N) (Fin N) κ)).Infinite →
    ∃ γ : Matrix (Fin N) (Fin N) (Polynomial κ), γ ≠ 1 ∧ γ.map (Polynomial.eval 0) = 1 ∧
      (∀ a b : κ, γ.map (Polynomial.eval (a + b)) = γ.map (Polynomial.eval a) * γ.map (Polynomial.eval b)) ∧
      ∀ (f : MvPolynomial (Fin N × Fin N) κ), (∀ g ∈ Γ, eval (fun z => g z.1 z.2) f = 0) →
        ∀ a : κ, eval (fun z => (γ z.1 z.2).eval a) f = 0

end Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames
