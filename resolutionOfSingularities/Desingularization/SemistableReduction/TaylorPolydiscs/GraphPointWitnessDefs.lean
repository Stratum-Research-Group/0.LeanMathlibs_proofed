import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
open scoped NNReal TensorProduct
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

def ExistsUltralimit : Prop :=
  ∀ (ι : Type u) (H : ι → Type u) [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)] (U : Ultrafilter ι),
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (R : Subring (∀ a, H a)) (π : R →+* K),
      Function.Surjective π ∧ (∀ x, x ∈ R ↔ ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C) ∧
      ∀ x : R, Filter.Tendsto (fun a => ‖(x : ∀ a, H a) a‖) U (nhds ‖π x‖)

def IntegralInverseFunction : Prop :=
  ∀ (j : ℕ) (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E),
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f m) ∧ constantCoeff (f m) = 0) → jacobianAtOrigin f ≠ 0 →
    (∃ s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E, (∀ m, constantCoeff (s m) = 0 ∧ subst s (f m) = (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) ∧
        subst f (s m) = (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)) ∧ ∀ m I, ‖coeff I (s m)‖ * ‖jacobianAtOrigin f‖ ^ (2 * I.degree) ≤ ‖jacobianAtOrigin f‖) ∧
    ∀ z z' : Fin j → E, ‖z‖ < ‖jacobianAtOrigin f‖ → ‖z'‖ < ‖jacobianAtOrigin f‖ → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (f m) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (f m)) → z = z'

variable (k : Type u) [Field k] (p : ℕ)

def AlmostOrthonormalPBasisOfTaylorBound : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CharP H p] (j a : ℕ) (f y : Fin j → H)
    (φ : H →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) (ν : ℝ), 0 < ν → ν ≤ 1 → (∀ m, ‖f m‖ ≤ 1) →
    (∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, basisMonomial y I * c I ^ p) →
    (∀ x, constantCoeff (φ x) = x) → (∀ m, φ (f m) = C (f m) + X m) →
    (∀ x I, ‖coeff I (φ x)‖ * ν ^ I.degree ≤ ‖x‖) →
    ∀ x : H, ∃! z : (Fin j → Fin (p ^ a)) → H, x = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a ∧
      ∀ I, ‖z I‖ ^ p ^ a ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖

section
variable {j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)

structure TowerLevel (Kh : Subfield G.E) (γ : ℝ) where
  r : ℕ
  w : Fin j → G.O
  tower : IsArtinSchreierTower p r fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  σ : G.E →+* G.E
  sig : IsTowerFieldMap G w σ
  deg : Module.finrank σ.fieldRange G.E = p ^ r
  towT : IsArtinSchreierTower p r fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))
  Kh_le : Kh ≤ σ.fieldRange
  U : Fin j → G.O
  U_int : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  U_mem : ∀ m, σ (G.ψ (U m)) ∈ Kh
  big : γ ≤ ‖jacobianAtOrigin fun m => G.taylor (G.ψ (U m))‖
  tn : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E
  tn_mem : ∀ m I, coeff I (tn m) ∈ Kh
  tn_eq : ∀ m, G.taylor (G.ψ (β m)) =
    subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a)))) (tn m)
  s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E
  s_inv : ∀ m, constantCoeff (s m) = 0 ∧
    subst s (G.taylor (G.ψ (U m)) - C (G.ψ (U m))) = (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) ∧
    subst (fun a => G.taylor (G.ψ (U a)) - C (G.ψ (U a))) (s m) = (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)
  s_le : ∀ m I, ‖coeff I (s m)‖ * γ ^ (2 * I.degree) ≤ γ

variable {p G β} {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ) {H : Type u} [NormedField H]

def TowerLevel.IsGraphPoint (ι : G.E →+* H) (x e : Fin j → H) (T : G.E →+* H) : Prop :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m)))) = Desingularization.NonarchimedeanAnalysis.evalTsum x (map (ι.comp L.σ) (L.s m))) ∧
  ∀ a, T a = Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (G.taylor a))

def IsGaussPoint (Om : Subfield H) (l : ℝ) (x : Fin j → H) : Prop :=
  (∀ m, ‖x m‖ = l) ∧ ∀ F : MvPolynomial (Fin j) H, (∀ I, F.coeff I ∈ Om) →
    ∀ I, ‖F.coeff I‖ * l ^ I.degree ≤ ‖MvPolynomial.eval x F‖

structure Realization (Kh : Subfield G.E) (l : ℝ) (z : G.E ⊗[Kh] G.E → ℝ) where
  H : Type u
  [instNormedFieldField : NormedField H]
  [um : IsUltrametricDist H]
  [cs : CompleteSpace H]
  [ac : IsAlgClosed H]
  baseSubfield : Subfield H
  isAlgClosed_baseSubfield : IsAlgClosed baseSubfield
  isClosed_baseSubfield : IsClosed (baseSubfield : Set H)
  ι₁ : G.E →+* H
  ι₂ : G.E →+* H
  iso : IsIsometric ι₁ ∧ IsIsometric ι₂
  mem : ∀ a, ι₁ a ∈ baseSubfield ∧ ι₂ a ∈ baseSubfield
  agree : ∀ a ∈ Kh, ι₁ a = ι₂ a
  real : ∀ (n : ℕ) (a b : Fin n → G.E), z (∑ i, a i ⊗ₜ b i) = ‖∑ i, ι₁ (a i) * ι₂ (b i)‖
  x : Fin j → H
  gauss : IsGaussPoint baseSubfield l x
attribute [instance] Realization.instNormedFieldField Realization.um Realization.cs Realization.ac

def TowerLevel.WitnessesDistLe {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) {l : ℝ}
    {z : G.E ⊗[Kh] G.E → ℝ} (R : Realization Kh l z) (c : ℝ) : Prop :=
  ∃ (e₁ e₂ : Fin j → R.H) (T₁ T₂ : G.E →+* R.H), L.IsGraphPoint R.ι₁ R.x e₁ T₁ ∧ L.IsGraphPoint R.ι₂ R.x e₂ T₂ ∧
    (∀ s, T₁ (b s) = T₂ (b s)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c
end

def FiniteFiberOrClosedSubfieldTower : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {j P _ _} G β => (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite ∨
  ∃ Kh : Subfield G.E, IsClosed (Kh : Set G.E) ∧ (∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) ∧
    (∀ m, G.ψ (β m) ∈ Kh) ∧
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
      d < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂ → ∀ a ∈ Kh, T₁ a = T₂ a) ∧
    ∀ γ : ℝ, 0 < γ → γ < 1 → Nonempty (TowerLevel p G β Kh γ)

def ExistsIntersectionLattice : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P], IsMaximalValuedField P →
    ∀ (A B : ℕ → Matrix (Fin j) (Fin j) P) (c : ℝ), 0 < c → (∀ n a b, ‖A n a b‖ ≤ 1 ∧ ‖B n a b‖ ≤ 1) →
      (∀ n, A (n + 1) = B n * A n) → (∀ n, c ≤ ‖(A n).det‖) →
      ∃ Ω : Matrix (Fin j) (Fin j) P, (∀ n a b, ‖(Ω * (A n)⁻¹) a b‖ ≤ 1) ∧
        ∀ γ : ℝ, γ < 1 → ∃ n, γ ≤ ‖(Ω * (A n)⁻¹).det‖

def ForallLevel (Y : ∀ {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
    {Kh : Subfield G.E} {γ : ℝ}, TowerLevel p G β Kh γ → ℝ → Prop) : Prop :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {_ P _ _} G β => ∀ (Kh : Subfield G.E) (γ l : ℝ) (L : TowerLevel p G β Kh γ),
    IsClosed (Kh : Set G.E) → (∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) → (∀ m, G.ψ (β m) ∈ Kh) →
    0 < l → l < γ ^ 2 → 0 < γ → γ < 1 → Y L l

def GraphPointsFiniteSeparated : Prop := ForallLevel k p fun {j P _ _ G β _ γ} L l => ∃ ρ s₀ : ℝ, ρ < 1 ∧ 0 < s₀ ∧
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : G.E →+* H) (x : Fin j → H),
    IsIsometric ι → ‖x‖ ≤ l →
    (∀ e T, L.IsGraphPoint ι x e T → ‖e‖ ≤ ρ ∧ IsIsometric T ∧ (∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) ∧
      (∀ c : P, T (G.ψ (algebraMap P G.O c)) = ι (G.ψ (algebraMap P G.O c))) ∧
      (∀ m, T (G.ψ (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x (map ι (L.tn m))) ∧
      (∀ m, T (L.σ (G.ψ (L.U m))) = ι (L.σ (G.ψ (L.U m))) + x m) ∧
      (∀ a, ‖T (L.σ a) - ι (L.σ a)‖ ≤ l / γ * ‖a‖) ∧
      ∀ e' T', L.IsGraphPoint ι x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖) ∧
    {e | ∃ T, L.IsGraphPoint ι x e T}.encard ≤ (p ^ L.r : ℕ) ∧
    (IsAlgClosed H → {e | ∃ T, L.IsGraphPoint ι x e T}.encard = (p ^ L.r : ℕ))

def AlmostOrthonormalPBasisOverGaussPoint : Prop := ForallLevel k p fun {j _ _ _ G _ Kh _} L l =>
  ∀ (z : G.E ⊗[Kh] G.E → ℝ) (R : Realization Kh l z) (H₀ H₁ : Subfield R.H) (ι : G.E →+* R.H) (e : Fin j → R.H)
    (T : G.E →+* R.H), (ι = R.ι₁ ∨ ι = R.ι₂) → L.IsGraphPoint ι R.x e T →
    (H₀ : Set R.H) = closure ((R.baseSubfield ⊔ Subfield.closure (Set.range R.x) : Subfield R.H) : Set R.H) →
    H₁ = H₀ ⊔ Subfield.closure (Set.range e) →
    (∀ m, IsSeparable H₀ (e m)) ∧ IsClosed (H₁ : Set R.H) ∧ (∀ a, T a ∈ H₁) ∧
    ∀ (ν : ℝ) (a : ℕ), 0 < ν → ν < l → ∀ y ∈ H₁, ∃! c : (Fin j → Fin (p ^ a)) → H₁,
      y = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * (c I : R.H) ^ p ^ a ∧
        ∀ I, ‖c I‖ ^ p ^ a ≤ ν⁻¹ ^ (j * p ^ a) * ‖y‖

def ExistsWitnessGap : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {_ P _ _} G β =>
  ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ), Desingularization.NonarchimedeanAnalysis.Polydisc.IsSeparableTriangularFrame G β k M b →
    Desingularization.NonarchimedeanAnalysis.Polydisc.DistanceLinearBound G β M b → 1 < c → Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c → ∃ c₁ c₂ l₀ : ℝ, 1 ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ c ∧ l₀ < 1 ∧
    ∀ (Kh : Subfield G.E) (γ l : ℝ) (L : TowerLevel p G β Kh γ), IsClosed (Kh : Set G.E) →
      (∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) → (∀ m, G.ψ (β m) ∈ Kh) → l₀ < l → 0 < l → l < γ ^ 2 →
      0 < γ → γ < 1 → ∀ (z : G.E ⊗[Kh] G.E → ℝ) (R : Realization Kh l z), L.WitnessesDistLe M b R c₂ → L.WitnessesDistLe M b R c₁

def WitnessIndependentOfRealization : Prop := ForallLevel k p fun {_ _ _ _ G _ Kh _} L l =>
  ∀ z ∈ tensorSpectrum Kh G.E G.E, Nonempty (Realization Kh l z) ∧
    ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ) (R R' : Realization Kh l z),
      L.WitnessesDistLe M b R c → L.WitnessesDistLe M b R' c

def WitnessSetClopenOfGap : Prop := ForallLevel k p fun {_ _ _ _ G β Kh _} L l =>
  ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c₁ c₂ : ℝ), Desingularization.NonarchimedeanAnalysis.Polydisc.IsSeparableTriangularFrame G β k M b →
    c₁ < c₂ → (∀ (z : G.E ⊗[Kh] G.E → ℝ) (R : Realization Kh l z), L.WitnessesDistLe M b R c₂ → L.WitnessesDistLe M b R c₁) →
    IsClopen ((↑) ⁻¹' {z | ∃ R : Realization Kh l z, L.WitnessesDistLe M b R c₁} : Set (tensorSpectrum Kh G.E G.E))

end Desingularization.SemistableReduction.UniversalPolydiscs
