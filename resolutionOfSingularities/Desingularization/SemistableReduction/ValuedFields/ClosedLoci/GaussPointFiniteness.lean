import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
open scoped NNReal TensorProduct
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

def UniformLimit : Prop :=
  ∀ (ι : Type u) (H : ι → Type u) [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)] (U : Ultrafilter ι),
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (R : Subring (∀ a, H a)) (π : R →+* K),
      Function.Surjective π ∧ (∀ x, x ∈ R ↔ ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C) ∧
      ∀ x : R, Filter.Tendsto (fun a => ‖(x : ∀ a, H a) a‖) U (nhds ‖π x‖)

def NewtonPolygon : Prop :=
  ∀ (j : ℕ) (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (f : Fin j → series j E),
    (∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f m) ∧ constantCoeff (f m) = 0) → linearPart f ≠ 0 →
    (∃ s : Fin j → series j E, (∀ m, constantCoeff (s m) = 0 ∧ subst s (f m) = (X m : series j E) ∧
        subst f (s m) = (X m : series j E)) ∧ ∀ m I, ‖coeff I (s m)‖ * ‖linearPart f‖ ^ (2 * I.degree) ≤ ‖linearPart f‖) ∧
    ∀ z z' : Fin j → E, ‖z‖ < ‖linearPart f‖ → ‖z'‖ < ‖linearPart f‖ → (∀ m, evalAt z (f m) = evalAt z' (f m)) → z = z'

variable (k : Type u) [Field k] (p : ℕ)

def pullbackBound : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CharP H p] (j a : ℕ) (f y : Fin j → H)
    (φ : H →+* series j H) (ν : ℝ), 0 < ν → ν ≤ 1 → (∀ m, ‖f m‖ ≤ 1) →
    (∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial y I * c I ^ p) →
    (∀ x, constantCoeff (φ x) = x) → (∀ m, φ (f m) = C (f m) + X m) →
    (∀ x I, ‖coeff I (φ x)‖ * ν ^ I.degree ≤ ‖x‖) →
    ∀ x : H, ∃! z : (Fin j → Fin (p ^ a)) → H, x = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a ∧
      ∀ I, ‖z I‖ ^ p ^ a ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖

section
variable {j : ℕ} {P : Type u} [NormedField P] (G : GlobalFrame p j P) (β : Fin j → G.O)

structure Level (Kh : Subfield G.E) (γ : ℝ) where
  r : ℕ
  w : Fin j → G.O
  tower : IsTower p r fun m => (w m : series j P)
  σ : G.E →+* G.E
  sig : IsSigmaStable G w σ
  deg : Module.finrank σ.fieldRange G.E = p ^ r
  towT : IsTower p r fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))
  Kh_le : Kh ≤ σ.fieldRange
  U : Fin j → G.O
  U_int : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (U m : series j P)
  U_mem : ∀ m, σ (G.ψ (U m)) ∈ Kh
  big : γ ≤ ‖linearPart fun m => G.taylor (G.ψ (U m))‖
  tn : Fin j → series j G.E
  tn_mem : ∀ m I, coeff I (tn m) ∈ Kh
  tn_eq : ∀ m, G.taylor (G.ψ (β m)) =
    subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a)))) (tn m)
  s : Fin j → series j G.E
  s_inv : ∀ m, constantCoeff (s m) = 0 ∧
    subst s (G.taylor (G.ψ (U m)) - C (G.ψ (U m))) = (X m : series j G.E) ∧
    subst (fun a => G.taylor (G.ψ (U a)) - C (G.ψ (U a))) (s m) = (X m : series j G.E)
  s_le : ∀ m I, ‖coeff I (s m)‖ * γ ^ (2 * I.degree) ≤ γ

variable {p G β} {Kh : Subfield G.E} {γ : ℝ} (L : Level p G β Kh γ) {H : Type u} [NormedField H]

def Level.point (ι : G.E →+* H) (x e : Fin j → H) (T : G.E →+* H) : Prop :=
  IsInDomain e ∧ (∀ m, evalAt e (map ι (G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m)))) = evalAt x (map (ι.comp L.σ) (L.s m))) ∧
  ∀ a, T a = evalAt e (map ι (G.taylor a))

def IsGaussPoint (Om : Subfield H) (l : ℝ) (x : Fin j → H) : Prop :=
  (∀ m, ‖x m‖ = l) ∧ ∀ F : MvPolynomial (Fin j) H, (∀ I, F.coeff I ∈ Om) →
    ∀ I, ‖F.coeff I‖ * l ^ I.degree ≤ ‖MvPolynomial.eval x F‖

structure Realization (Kh : Subfield G.E) (l : ℝ) (z : G.E ⊗[Kh] G.E → ℝ) where
  H : Type u
  [instNormalForm : NormedField H]
  [um : IsUltrametricDist H]
  [cs : CompleteSpace H]
  [ac : IsAlgClosed H]
  domain : Subfield H
  acyclic_domain : IsAlgClosed domain
  isClosed_domain : IsClosed (domain : Set H)
  ι₁ : G.E →+* H
  ι₂ : G.E →+* H
  iso : Desingularization.SemistableReduction.RegularModels.HullDynamics.iso ι₁ ∧ Desingularization.SemistableReduction.RegularModels.HullDynamics.iso ι₂
  mem : ∀ a, ι₁ a ∈ domain ∧ ι₂ a ∈ domain
  agree : ∀ a ∈ Kh, ι₁ a = ι₂ a
  real : ∀ (n : ℕ) (a b : Fin n → G.E), z (∑ i, a i ⊗ₜ b i) = ‖∑ i, ι₁ (a i) * ι₂ (b i)‖
  x : Fin j → H
  gauss : IsGaussPoint domain l x
attribute [instance] Realization.instNormalForm Realization.um Realization.cs Realization.ac

def Level.witness {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) {l : ℝ}
    {z : G.E ⊗[Kh] G.E → ℝ} (R : Realization Kh l z) (c : ℝ) : Prop :=
  ∃ (e₁ e₂ : Fin j → R.H) (T₁ T₂ : G.E →+* R.H), L.point R.ι₁ R.x e₁ T₁ ∧ L.point R.ι₂ R.x e₂ T₂ ∧
    (∀ s, T₁ (b s) = T₂ (b s)) ∧ LengthLe G M T₁ T₂ c
end

def TowerOutput : Prop := HasPropertyEverywhere k p fun {j P _ _} G β => (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)).Finite ∨
  ∃ Kh : Subfield G.E, IsClosed (Kh : Set G.E) ∧ (∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) ∧
    (∀ m, G.ψ (β m) ∈ Kh) ∧
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
      d < 1 → partner G β d T₁ T₂ → ∀ a ∈ Kh, T₁ a = T₂ a) ∧
    ∀ γ : ℝ, 0 < γ → γ < 1 → Nonempty (Level p G β Kh γ)

def LatticeInfimum : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P], IsMaximallyComplete P →
    ∀ (A B : ℕ → Matrix (Fin j) (Fin j) P) (c : ℝ), 0 < c → (∀ n a b, ‖A n a b‖ ≤ 1 ∧ ‖B n a b‖ ≤ 1) →
      (∀ n, A (n + 1) = B n * A n) → (∀ n, c ≤ ‖(A n).det‖) →
      ∃ Ω : Matrix (Fin j) (Fin j) P, (∀ n a b, ‖(Ω * (A n)⁻¹) a b‖ ≤ 1) ∧
        ∀ γ : ℝ, γ < 1 → ∃ n, γ ≤ ‖(Ω * (A n)⁻¹).det‖

def ForAllLevels (Y : ∀ {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] {G : GlobalFrame p j P} {β : Fin j → G.O}
    {Kh : Subfield G.E} {γ : ℝ}, Level p G β Kh γ → ℝ → Prop) : Prop :=
  HasPropertyEverywhere k p fun {_ P _ _} G β => ∀ (Kh : Subfield G.E) (γ l : ℝ) (L : Level p G β Kh γ),
    IsClosed (Kh : Set G.E) → (∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) → (∀ m, G.ψ (β m) ∈ Kh) →
    0 < l → l < γ ^ 2 → 0 < γ → γ < 1 → Y L l

def PointProperties : Prop := ForAllLevels k p fun {j P _ _ G β _ γ} L l => ∃ ρ s₀ : ℝ, ρ < 1 ∧ 0 < s₀ ∧
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : G.E →+* H) (x : Fin j → H),
    iso ι → ‖x‖ ≤ l →
    (∀ e T, L.point ι x e T → ‖e‖ ≤ ρ ∧ iso T ∧ (∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) ∧
      (∀ c : P, T (G.ψ (algebraMap P G.O c)) = ι (G.ψ (algebraMap P G.O c))) ∧
      (∀ m, T (G.ψ (β m)) = evalAt x (map ι (L.tn m))) ∧
      (∀ m, T (L.σ (G.ψ (L.U m))) = ι (L.σ (G.ψ (L.U m))) + x m) ∧
      (∀ a, ‖T (L.σ a) - ι (L.σ a)‖ ≤ l / γ * ‖a‖) ∧
      ∀ e' T', L.point ι x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖) ∧
    {e | ∃ T, L.point ι x e T}.encard ≤ (p ^ L.r : ℕ) ∧
    (IsAlgClosed H → {e | ∃ T, L.point ι x e T}.encard = (p ^ L.r : ℕ))

def DegreeBound : Prop := ForAllLevels k p fun {j _ _ _ G _ Kh _} L l =>
  ∀ (z : G.E ⊗[Kh] G.E → ℝ) (R : Realization Kh l z) (H₀ H₁ : Subfield R.H) (ι : G.E →+* R.H) (e : Fin j → R.H)
    (T : G.E →+* R.H), (ι = R.ι₁ ∨ ι = R.ι₂) → L.point ι R.x e T →
    (H₀ : Set R.H) = closure ((R.domain ⊔ Subfield.closure (Set.range R.x) : Subfield R.H) : Set R.H) →
    H₁ = H₀ ⊔ Subfield.closure (Set.range e) →
    (∀ m, IsSeparable H₀ (e m)) ∧ IsClosed (H₁ : Set R.H) ∧ (∀ a, T a ∈ H₁) ∧
    ∀ (ν : ℝ) (a : ℕ), 0 < ν → ν < l → ∀ y ∈ H₁, ∃! c : (Fin j → Fin (p ^ a)) → H₁,
      y = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * (c I : R.H) ^ p ^ a ∧
        ∀ I, ‖c I‖ ^ p ^ a ≤ ν⁻¹ ^ (j * p ^ a) * ‖y‖

def Finiteness : Prop := HasPropertyEverywhere k p fun {_ P _ _} G β =>
  ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ), IsFramed G β k M b →
    window G β M b → 1 < c → IsSeparatedAt G β M b c → ∃ c₁ c₂ l₀ : ℝ, 1 ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ c ∧ l₀ < 1 ∧
    ∀ (Kh : Subfield G.E) (γ l : ℝ) (L : Level p G β Kh γ), IsClosed (Kh : Set G.E) →
      (∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) → (∀ m, G.ψ (β m) ∈ Kh) → l₀ < l → 0 < l → l < γ ^ 2 →
      0 < γ → γ < 1 → ∀ (z : G.E ⊗[Kh] G.E → ℝ) (R : Realization Kh l z), L.witness M b R c₂ → L.witness M b R c₁

def witnessInduction : Prop := ForAllLevels k p fun {_ _ _ _ G _ Kh _} L l =>
  ∀ z ∈ specPair Kh G.E G.E, Nonempty (Realization Kh l z) ∧
    ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ) (R R' : Realization Kh l z),
      L.witness M b R c → L.witness M b R' c

def FiniteClopen : Prop := ForAllLevels k p fun {_ _ _ _ G β Kh _} L l =>
  ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c₁ c₂ : ℝ), IsFramed G β k M b →
    c₁ < c₂ → (∀ (z : G.E ⊗[Kh] G.E → ℝ) (R : Realization Kh l z), L.witness M b R c₂ → L.witness M b R c₁) →
    IsClopen ((↑) ⁻¹' {z | ∃ R : Realization Kh l z, L.witness M b R c₁} : Set (specPair Kh G.E G.E))

end Desingularization.SemistableReduction.RegularModels.HullDynamics
