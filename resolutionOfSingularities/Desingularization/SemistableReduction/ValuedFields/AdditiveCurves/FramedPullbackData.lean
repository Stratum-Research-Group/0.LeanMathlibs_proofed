import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

section
variable {m : ℕ}
def IsUpperTriangular {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) : Prop :=
  (∀ a, g a a = 1) ∧ ∀ a l, a < l → g a l = 0
noncomputable def substitution {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R := aeval fun a => ∑ l, C (g a l) * X l
noncomputable def extension {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ)) :
    Submodule R (MvPolynomial (Fin m) R) := Submodule.span R (map φ '' J)
def Stabilizer {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) R) : Prop := IsUpperTriangular g ∧ ∀ G ∈ extension φ J, substitution g G ∈ extension φ J
def IsWound {κ : Type u} [Field κ] (J : Set (MvPolynomial (Fin m) κ)) : Prop :=
  ∀ γ : Matrix (Fin m) (Fin m) (Polynomial (SeparableClosure κ)),
    Stabilizer (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J γ →
    γ.map (fun f => f.coeff 0) = 1 → γ = 1
def BoundedDegree {κ : Type u} [CommRing κ] (J : Set (MvPolynomial (Fin m) κ)) : Prop :=
  ∃ N, ∀ G ∈ J, G.totalDegree ≤ N
variable {E : Type u} [NormedField E]
def reduction [IsUltrametricDist E] (M : Matrix (Fin m) (Fin m) E) (I : Set (MvPolynomial (Fin m) E)) :
    Set (MvPolynomial (Fin m) (residue E)) :=
  {Gb | ∃ G : MvPolynomial (Fin m) E, substitution M G ∈ Submodule.span E I ∧
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction (G : MvPowerSeries (Fin m) E) Gb}
def LiesWithin (M₁ M₂ : Matrix (Fin m) (Fin m) E) (ρ : ℝ) : Prop :=
  ∀ a l, ‖(M₁ * M₂⁻¹) a l‖ ≤ ρ ∧ ‖(M₂ * M₁⁻¹) a l‖ ≤ ρ
def IsFramedIn (K : Subfield E) (c : Fin m → E) (M : Matrix (Fin m) (Fin m) E) : Prop :=
  (∀ a, M a a = c a) ∧ (∀ a l, a < l → M a l = 0) ∧ ∀ a l, M a l ∈ K
def AlmostPullback (p : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (u : σ → E) (ρ : ℝ) : Prop :=
  (∀ s, ‖u s‖ ≤ 1) ∧ (∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p) ∧
    ∀ (a : (σ → Fin p) → E) J, ‖a J‖ ^ p ≤ ρ * ‖∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p‖
end

structure FramedDatum (p : ℕ) (E : Type u) [NormedField E] where
  P : Subfield E
  perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x
  onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P, ‖x‖ = ρ
  j : ℕ
  u : Fin j → E
  opb : IsOrthogonalBasis p u
  B : Subfield E
  m : ℕ
  M : Matrix (Fin m) (Fin m) E
  diag : ∀ a, M a a ∈ P ∧ M a a ≠ 0
  tri : ∀ a l, a < l → M a l = 0
  I : Set (MvPolynomial (Fin m) E)
  rat : ∀ G ∈ I, ∀ α, G.coeff α ∈ B
  deg : BoundedDegree I

variable (p : ℕ)
def IsPullback {κ : Type u} [Field κ] {σ : Type} [Fintype σ] [DecidableEq σ] (u : σ → κ) : Prop :=
  ∀ x : κ, ∃! a : (σ → Fin p) → κ, x = ∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p

def IsSeparablyWound : Prop :=
  ∀ (κ κ' : Type u) [Field κ] [Field κ'] [CharP κ p] (φ : κ →+* κ') (j e m : ℕ) (u : Fin j → κ)
    (b : Fin e → κ') (J : Set (MvPolynomial (Fin m) κ)), IsPullback p u →
    IsPullback p (Sum.elim (fun s => φ (u s)) b) → BoundedDegree J → (IsWound J ↔ IsWound (map φ '' J)) ∧
    ∀ g : Matrix (Fin m) (Fin m) κ, IsUpperTriangular g → (IsWound J ↔ IsWound (substitution g '' J))

noncomputable def additiveSystem {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R) {N c : ℕ}
    (d : Fin N → ℕ) (α : Fin N → ℕ → Fin c → κ) (x : Fin N → R) (b : Fin c) : R :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1), φ (α l i b) * x l ^ p ^ i

def ExistsFrame : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j m : ℕ) (u : Fin j → κ) (J : Set (MvPolynomial (Fin m) κ)),
    IsPullback p u → BoundedDegree J → IsWound J →
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E], (∀ ρ : ℝ, 0 ≤ ρ → ∃ x : E, ‖x‖ = ρ ∧
      ∀ e : ℕ, ∃ y, y ^ p ^ e = x) →
  ∀ (φ₁ φ₂ : κ →+* E) (e : ℕ) (b : Fin e → E), (∀ x, x ≠ 0 → ‖φ₁ x‖ = 1 ∧ ‖φ₂ x‖ = 1) →
    IsOrthogonalBasis p (Sum.elim (fun s => φ₁ (u s)) b) →
  ∀ τ : Matrix (Fin m) (Fin m) E, IsUpperTriangular τ → (extension φ₁ J).map (substitution τ).toLinearMap = extension φ₂ J →
    ∀ a l, ‖τ a l‖ ≤ 1

def cone : Prop :=
  ∀ (H : ℕ → Type u) [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)] (t : ℕ → ℝ)
    (U : Ultrafilter ℕ), (∀ n, 0 < t n) →
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (R : Subring (∀ n, H n))
      (π : R →+* K), Function.Surjective π ∧
      (∀ x, x ∈ R ↔ ∃ C : ℝ, ∀ n, ‖x n‖ ≤ Real.exp (C * t n)) ∧
      ∀ x : R, Filter.Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (nhds ‖π x‖)

def FramedDatum.Window {p : ℕ} {E : Type u} [NormedField E] (F : FramedDatum p E) (e : ℕ) : Prop :=
  ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ x, x ∈ F.B ∨ x ∈ F.P → T₁ x = T₂ x) → 0 ≤ μ →
    AlmostPullback p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    AlmostPullback p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    LiesWithin (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    LiesWithin (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

def ExistsWindow : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (F : FramedDatum p E),
    IsWound (reduction F.M F.I) → ∀ e, F.Window e

def TensorThreeThree : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (F : FramedDatum p E) (T : E →+* Kb) (Kc : Subfield Kb)
    (e n : ℕ) (b : Fin e → Kb) (z : Fin n → Kc), F.Window e → (∀ x, ‖T x‖ = ‖x‖) →
    IsClosed (Kc : Set Kb) → (∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ Kc) → IsOrthogonalBasis p z →
    IsOrthogonalBasis p (fun s => (z s : Kb)) → IsOrthogonalBasis p (Sum.elim (fun s => T (F.u s)) b) →
    ∃ (θ : Kb) (K1 : Subfield Kb), IsSeparable Kc θ ∧ K1 = Kc ⊔ Subfield.closure {θ} ∧
      ∀ ρ : ℝ, 1 < ρ → ∃ M', IsFramedIn K1 (fun a => T (F.M a a)) M' ∧ LiesWithin M' (F.M.map T) ρ

def ExistsUpperTriangularFrame : Prop :=
  ∀ (K M N : Type u) [NormedField K] [NormedField M] [NormedField N] [IsUltrametricDist M]
    [IsUltrametricDist N] [CharP K p] (f : K →+* M) (g : K →+* N) (n : ℕ) (z : Fin n → K),
    (∀ x, ‖f x‖ = ‖x‖ ∧ ‖g x‖ = ‖x‖) → IsOrthogonalBasis p z → IsOrthogonalBasis p (fun s => f (z s)) →
    IsOrthogonalBasis p (fun s => g (z s)) →
    ∃ (S : Type u) (_ : NormedField S) (_ : IsUltrametricDist S) (_ : CompleteSpace S)
      (f' : M →+* S) (g' : N →+* S), (∀ x, ‖f' x‖ = ‖x‖) ∧ (∀ x, ‖g' x‖ = ‖x‖) ∧
      f'.comp f = g'.comp g ∧ IsOrthogonalBasis p fun s => f' (f (z s))

def numWindows {M : Type u} [NormedField M] (K1 : Subfield M) : Prop :=
  ∀ (N c : ℕ) (d : Fin N → ℕ) (α : Fin N → ℕ → Fin c → M), (∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1) →
    (∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, α l (d l) b * x l ^ p ^ d l‖) →
    ∀ ξ : Fin N → M, (∀ l, differential (ξ l) K1 ≤ 1) →
      (∀ b, differential (additiveSystem p (RingHom.id M) d α ξ b) K1 < 1) → ∀ l, differential (ξ l) K1 < 1

def descent : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p] (F : FramedDatum p M)
    (K1 : Subfield M) (z : Fin F.j → K1), IsClosed (K1 : Set M) → F.P ≤ K1 → F.B ≤ K1 →
    (∀ s, (z s : M) = F.u s) → IsOrthogonalBasis p z → (∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) →
    numWindows p K1 → IsWound (reduction F.M F.I) →
    (∀ ρ : ℝ, 1 < ρ → ∃ M', IsFramedIn K1 (fun a => F.M a a) M' ∧ LiesWithin M' F.M ρ) →
    ∃ M', IsFramedIn K1 (fun a => F.M a a) M' ∧ LiesWithin M' F.M 1

def SemistableReductionDimThree : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (F : FramedDatum p E) (T : E →+* Kb) (K'' Kc : Subfield Kb)
    (j e e' : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (b : Fin e' → Kb) (θ₀ : Kb),
    IsWound (reduction F.M F.I) → (∀ x, ‖T x‖ = ‖x‖) → Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K'' → (∀ x ∈ F.P, T x ∈ K'') →
    IsOrthogonalBasis p u'' → IsOrthogonalBasis p (Sum.elim (fun a => (u'' a : Kb)) s) →
    IsOrthogonalBasis p (Sum.elim (fun a => T (F.u a)) b) →
    (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) →
    IsSeparable Kc θ₀ → (∀ x ∈ F.B, T x ∈ Kc ⊔ Subfield.closure {θ₀}) →
    ∃ (θ : Kb) (g : Polynomial Kc) (K1 : Subfield Kb), K1 = Kc ⊔ Subfield.closure {θ} ∧ θ₀ ∈ K1 ∧
      g.Monic ∧ (∀ i, ‖g.coeff i‖ ≤ 1) ∧ Polynomial.aeval θ g = 0 ∧
      ‖Polynomial.aeval θ (Polynomial.derivative g)‖ = 1 ∧
      ∃ M', IsFramedIn K1 (fun a => T (F.M a a)) M' ∧ LiesWithin M' (F.M.map T) 1

def UnipotentCurve : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] (N : ℕ) (Γ : Submonoid (Matrix (Fin N) (Fin N) κ)),
    (∀ g ∈ Γ, IsUpperTriangular g) → (Γ : Set (Matrix (Fin N) (Fin N) κ)).Infinite →
    ∃ γ : Matrix (Fin N) (Fin N) (Polynomial κ), γ ≠ 1 ∧ γ.map (Polynomial.eval 0) = 1 ∧
      (∀ a b : κ, γ.map (Polynomial.eval (a + b)) = γ.map (Polynomial.eval a) * γ.map (Polynomial.eval b)) ∧
      ∀ (f : MvPolynomial (Fin N × Fin N) κ), (∀ g ∈ Γ, eval (fun z => g z.1 z.2) f = 0) →
        ∀ a : κ, eval (fun z => (γ z.1 z.2).eval a) f = 0

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree
