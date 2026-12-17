import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericalCompletenessDefs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

structure MixedCharValuedField (p : ℕ) (e : ℝ) (kF : Type u) [Field kF] where
  F : Type u
  [instField : Field F]
  v : Valuation F ℝ≥0
  ρ : v.integer →+* kF
  ρ_surj : Function.Surjective ρ
  ρ_ker : ∀ x : v.integer, ρ x = 0 ↔ v (x : F) < 1
  v_p : ((v (p : F) : ℝ≥0) : ℝ) = Real.exp (-e)

attribute [instance] MixedCharValuedField.instField

def MixedCharValuedField.IsValue {p : ℕ} {e : ℝ} {kF : Type u} [Field kF] (D : MixedCharValuedField p e kF) (g : ℝ) : Prop := ∃ x : D.F, ((D.v x : ℝ≥0) : ℝ) = Real.exp (-g)

structure MixedCharValuedField.ValueSection {p : ℕ} {e : ℝ} {kF : Type u} [Field kF] (D : MixedCharValuedField p e kF) where
  s : ℝ → D.F
  s_val : ∀ g, D.IsValue g → ((D.v (s g) : ℝ≥0) : ℝ) = Real.exp (-g)
  s_add : ∀ g h, D.IsValue g → D.IsValue h → s (g + h) = s g * s h
  s_e : s e = (p : D.F)

def ExistsValuationSection : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (kF : Type u) [Field kF] (D : MixedCharValuedField p e kF) [IsAlgClosed D.F], Nonempty D.ValueSection

def IsMatchedPair {p : ℕ} [Fact p.Prime] {e : ℝ} {kF κ : Type u} [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (D : MixedCharValuedField p e kF) (s : D.ValueSection) (ι : kF →+* κ) (x : D.F) (y : TeichmullerSeries p e κ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (y ≠ 0 ∧ ((D.v x : ℝ≥0) : ℝ) = Real.exp (-y.order) ∧ ∃ u : D.v.integer, (u : D.F) * s.s y.order = x ∧ ι (D.ρ u) = y.leadingCoeff)

def ExistsEmbeddingExtendingMatchedSubring : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (kF κ : Type u) [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (D : MixedCharValuedField p e kF) [IsAlgClosed D.F] (s : D.ValueSection) (ι : kF →+* κ) (G : AddSubgroup ℝ) (A : Subfield κ),
    e ∈ G → (∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g) → (∀ g, D.IsValue g → g ∈ G) → IsAlgClosed A → (∀ a, ι a ∈ A) →
    ∀ 𝒢₀ : Subring (D.F × TeichmullerSeries p e κ), (∀ q ∈ 𝒢₀, IsMatchedPair D s ι q.1 q.2 ∧ q.2 ∈ coeffSupportSet G A.toSubring) →
    ∃ j : D.F →+* TeichmullerSeries p e κ, (∀ x, IsMatchedPair D s ι x (j x) ∧ j x ∈ coeffSupportSet G A.toSubring) ∧ ∀ q ∈ 𝒢₀, j q.1 = q.2

def IntCastMatched : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (kF κ : Type u) [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (D : MixedCharValuedField p e kF) (s : D.ValueSection) (ι : kF →+* κ) (G : AddSubgroup ℝ) (A : Subring κ), e ∈ G →
    ∀ n : ℤ, IsMatchedPair D s ι (n : D.F) (n : TeichmullerSeries p e κ) ∧ (n : TeichmullerSeries p e κ) ∈ coeffSupportSet G A

def IsometryOfIsMatchedPair : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (kF κ : Type u) [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (D : MixedCharValuedField p e kF) (s : D.ValueSection) (ι : kF →+* κ) (j : D.F →+* TeichmullerSeries p e κ), (∀ x, IsMatchedPair D s ι x (j x)) →
    (∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) ∧ ∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u)

def ExistsSectionOfIsometricEmbedding : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (kF κ : Type u) [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (D : MixedCharValuedField p e kF) [IsAlgClosed D.F] (ι : kF →+* κ) (j : D.F →+* TeichmullerSeries p e κ), (∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) →
    (∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u)) → (∀ x, ∃ a : kF, ι a = (j x).leadingCoeff) →
    ∃ s : D.ValueSection, ∀ x, IsMatchedPair D s ι x (j x)

def ExistsIsometricEmbedding : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (kF κ : Type u) [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (D : MixedCharValuedField p e kF) [IsAlgClosed D.F] (ι : kF →+* κ) (G : AddSubgroup ℝ), (∀ g, g ∈ G ↔ D.IsValue g) →
    ∃ (s : D.ValueSection) (j : D.F →+* TeichmullerSeries p e κ), (∀ x, IsMatchedPair D s ι x (j x)) ∧ (∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) ∧
      (∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u)) ∧ ∀ x, j x ∈ coeffSupportSet G ι.fieldRange.toSubring

def IsAlgClosedResidueField : Prop :=
  ∀ (p : ℕ) (e : ℝ) (kF κ : Type u) [Field kF] [Field κ] (D : MixedCharValuedField p e kF) [IsAlgClosed D.F] (ι : kF →+* κ), IsAlgClosed ι.fieldRange

def ValuesDivisible : Prop :=
  ∀ (p : ℕ) (e : ℝ) (kF : Type u) [Field kF] (D : MixedCharValuedField p e kF) [IsAlgClosed D.F] (g : ℝ), D.IsValue g → ∀ n : ℕ, 0 < n →
    ∃ h : ℝ, D.IsValue h ∧ (n : ℝ) * h = g

theorem existsIsometricEmbedding_of_existsValuationSection (hs : ExistsValuationSection.{u}) (hb : ExistsEmbeddingExtendingMatchedSubring.{u}) (hd : IntCastMatched.{u}) (hm : IsometryOfIsMatchedPair.{u}) (hr : IsAlgClosedResidueField.{u}) (hv : ValuesDivisible.{u}) : ExistsIsometricEmbedding.{u} := by
  intro p _ e he kF κ _ _ _ _ _ D _ ι G hG
  obtain ⟨s⟩ := hs p e he kF D
  have heG : e ∈ G := (hG e).2 ⟨(p : D.F), D.v_p⟩
  have hdiv : ∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g := fun g hg n hn => by
    obtain ⟨h, hh, h2⟩ := hv p e kF D g ((hG g).1 hg) n hn
    exact ⟨h, (hG h).2 hh, h2⟩
  obtain ⟨j, hj, -⟩ := hb p e he kF κ D s ι G ι.fieldRange heG hdiv (fun g hg => (hG g).2 hg) (hr p e kF κ D ι) (fun a => ⟨a, rfl⟩)
    (Int.castRingHom (D.F × TeichmullerSeries p e κ)).range (by
      rintro _ ⟨n, rfl⟩
      simpa using hd p e he kF κ D s ι G ι.fieldRange.toSubring heG n)
  have h3 := hm p e he kF κ D s ι j fun x => (hj x).1
  exact ⟨s, j, fun x => (hj x).1, h3.1, h3.2, fun x => (hj x).2⟩

def ValuationExtendsToAlgebraicClosure : Prop :=
  ∀ (L : Type u) [Field L] (w : Valuation L ℝ≥0), ∃ w' : Valuation (AlgebraicClosure L) ℝ≥0, ∀ x : L, w' (algebraMap L (AlgebraicClosure L) x) = w x

def AbhyankarValueGroupFinite : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L] (w : Valuation L ℝ≥0) (t : Finset L),
    (∀ x : L, IsAlgebraic (IntermediateField.adjoin F (t : Set L)) x) →
    ∃ E : Finset L, (∀ ε ∈ E, ε ≠ 0) ∧ ∀ f : L, f ≠ 0 → ∃ (N : ℕ) (γ : F) (n : L → ℤ) (u : L), 0 < N ∧ w u = 1 ∧
      f ^ N = algebraMap F L γ * (∏ ε ∈ E, ε ^ n ε) * u

def AbhyankarResidueAlgebraic : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L] (w : Valuation L ℝ≥0) (t : Finset L),
    (∀ x : L, IsAlgebraic (IntermediateField.adjoin F (t : Set L)) x) →
    ∃ T : Finset L, (∀ τ ∈ T, w τ ≤ 1) ∧ ∀ u : L, w u ≤ 1 → ∃ Q : Polynomial L,
      (∀ i, Q.coeff i ∈ Subring.closure ({x : L | (∃ γ : F, algebraMap F L γ = x) ∧ w x ≤ 1} ∪ (T : Set L))) ∧ (∃ i, w (Q.coeff i) = 1) ∧ w (Q.eval u) < 1

def ExistsAlgebraicIndependentOver : Prop :=
  ∀ (κ : Type u) [Field κ] (k₁ κ₁ : Subfield κ) (t : Finset κ), k₁ ≤ κ₁ → (∀ a ∈ κ₁, IsAlgebraic (IntermediateField.adjoin k₁ (t : Set κ)) a) →
    (∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent k₁ a) → ∀ m : ℕ, ∃ a : Fin m → κ, AlgebraicIndependent κ₁ a

def ExistsIsometricEmbeddingOfFiniteTranscendence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (kF κ : Type u) [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [IsAlgClosed κ]
    [NormedFieldModel p e κ] [Algebra kF κ] (D : MixedCharValuedField p e kF) [IsAlgClosed D.F] (s : D.ValueSection) (j : D.F →+* TeichmullerSeries p e κ),
    (∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent kF a) → (∀ x, IsMatchedPair D s (algebraMap kF κ) x (j x)) →
    ∀ (L : Type u) [Field L] [Algebra D.F L] (w : Valuation L ℝ≥0), (∀ x : D.F, w (algebraMap D.F L x) = D.v x) →
    (∃ t : Finset L, ∀ x : L, IsAlgebraic (IntermediateField.adjoin D.F (t : Set L)) x) →
    ∃ J : L →+* TeichmullerSeries p e κ, (∀ x : D.F, J (algebraMap D.F L x) = j x) ∧ ∀ x : L, ‖J x‖ = ((w x : ℝ≥0) : ℝ)

def ExistsIsometricRingEquivExtending : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [IsAlgClosed κ] [NormedFieldModel p e κ]
    (k₁ : Subfield κ) (G : AddSubgroup ℝ) (F₁ L : Subfield (TeichmullerSeries p e κ)), IsAlgClosed k₁ → IsAlgClosed F₁ →
    (∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent k₁ a) → (∀ x ∈ F₁, x ∈ coeffSupportSet G k₁.toSubring) →
    (∀ g ∈ G, ∃ x ∈ F₁, x ≠ 0 ∧ x.order = g) → (∀ a ∈ k₁, ∃ x ∈ F₁, ‖x‖ ≤ 1 ∧ x.coeff 0 = a) → F₁ ≤ L →
    (∃ t : Finset (TeichmullerSeries p e κ), ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set (TeichmullerSeries p e κ))) x) →
    ∀ σ : L →+* TeichmullerSeries p e κ, (∀ x : L, ‖σ x‖ = ‖(x : TeichmullerSeries p e κ)‖) → (∀ x : L, (x : TeichmullerSeries p e κ) ∈ F₁ → σ x = x) →
    ∃ T : TeichmullerSeries p e κ ≃+* TeichmullerSeries p e κ, (∀ x, ‖T x‖ = ‖x‖) ∧ ∀ x : L, T x = σ x

def GaussNormLeOfAlgebraicIndependent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (L : Subfield (TeichmullerSeries p e κ)) (κ₁ : Subfield κ), (∀ f ∈ L, f.leadingCoeff ∈ κ₁) → ∀ (m : ℕ) (a : Fin m → κ) (g : Fin m → ℝ),
    AlgebraicIndependent κ₁ a → ∀ (f : MvPolynomial (Fin m) L) (I : Fin m →₀ ℕ),
    ‖((f.coeff I : L) : TeichmullerSeries p e κ)‖ * Real.exp (-(∑ i, (I i : ℝ) * g i)) ≤ ‖MvPolynomial.aeval (fun i => (single (g i) (a i) : TeichmullerSeries p e κ)) f‖

def LeadingCoeffsAlgebraicOverFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [IsAlgClosed κ] [NormedFieldModel p e κ]
    (k₁ : Subfield κ) (G : AddSubgroup ℝ) (F₁ L : Subfield (TeichmullerSeries p e κ)), (∀ x ∈ F₁, x ∈ coeffSupportSet G k₁.toSubring) →
    (∀ g ∈ G, ∃ x ∈ F₁, x ≠ 0 ∧ x.order = g) → (∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g) → F₁ ≤ L →
    (∃ t : Finset (TeichmullerSeries p e κ), ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set (TeichmullerSeries p e κ))) x) →
    ∃ (κ₁ : Subfield κ) (t : Finset κ), k₁ ≤ κ₁ ∧ IsAlgClosed κ₁ ∧ (∀ f ∈ L, f.leadingCoeff ∈ κ₁) ∧ ∀ a ∈ κ₁, IsAlgebraic (IntermediateField.adjoin k₁ (t : Set κ)) a

def ExistsRingEquivExtendingNearIdentity : Prop :=
  ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [IsAlgClosed F], SphericallyComplete F →
  ∀ (L : Subfield F) (σ : L →+* F), (∀ x : L, x ≠ 0 → ‖σ x - x‖ < ‖(x : F)‖) →
    ∃ ρ : F ≃+* F, (∀ x : F, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) ∧ ∀ x : L, ρ x = σ x

def ExistsRingEquivMapsToOfCoeffAgree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [IsAlgClosed κ] [NormedFieldModel p e κ]
    (A : Subfield κ) (b b' : TeichmullerSeries p e κ) (l : ℝ), IsAlgClosed A → b.coeff l ∉ A → (∀ g < l, b.coeff g ∈ A) → (∀ g ≤ l, b'.coeff g = b.coeff g) →
    ∃ ρ : TeichmullerSeries p e κ ≃+* TeichmullerSeries p e κ, (∀ x, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) ∧ ρ b = b' ∧ ∀ c ∈ (coeffSupportSet ⊤ A.toSubring : Set (TeichmullerSeries p e κ)), ρ c = c

def TwistIsRingHom : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (χ : Multiplicative ℝ →* Rˣ), χ (Multiplicative.ofAdd e) = 1 →
    (∀ x y : TeichmullerSeries p e R, twist (fun g => (χ (Multiplicative.ofAdd g) : R)) (x + y) =
        twist (fun g => (χ (Multiplicative.ofAdd g) : R)) x + twist (fun g => (χ (Multiplicative.ofAdd g) : R)) y) ∧
    (∀ x y : TeichmullerSeries p e R, twist (fun g => (χ (Multiplicative.ofAdd g) : R)) (x * y) =
        twist (fun g => (χ (Multiplicative.ofAdd g) : R)) x * twist (fun g => (χ (Multiplicative.ofAdd g) : R)) y) ∧
    twist (fun g => (χ (Multiplicative.ofAdd g) : R)) (1 : TeichmullerSeries p e R) = 1

def ValuationSubringPerfect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] (𝒪 : ValuationSubring κ), ∀ a ∈ 𝒪, ∃ b ∈ 𝒪, b ^ p = a

def HasNonnegSupport {p : ℕ} {e : ℝ} {R : Type u} [Zero R] (x : TeichmullerSeries p e R) : Prop := ∀ h < 0, x.coeff h = 0

def HasPosSupport {p : ℕ} {e : ℝ} {R : Type u} [Zero R] (x : TeichmullerSeries p e R) : Prop := ∀ h ≤ 0, x.coeff h = 0

def IsUnitIffCoeffZeroIsUnit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (x : TeichmullerSeries p e R),
    HasNonnegSupport x → ((∃ y : TeichmullerSeries p e R, HasNonnegSupport y ∧ x * y = 1) ↔ IsUnit (x.coeff 0))

def ExistsLimitOfCoeffStationary : Prop :=
  ∀ (p : ℕ) (e : ℝ) (R : Type u) [Zero R] (x : ℕ → TeichmullerSeries p e R),
    (∀ g : ℝ, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ h < g, (x m).coeff h = (x n).coeff h) →
    ∃ y : TeichmullerSeries p e R, ∀ g : ℝ, ∃ N, ∀ n ≥ N, ∀ h < g, y.coeff h = (x n).coeff h

def ExistsUniqueRootHensel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (f : Polynomial (TeichmullerSeries p e R)) (b₀ : TeichmullerSeries p e R), (∀ i, HasNonnegSupport (f.coeff i)) → HasNonnegSupport b₀ → IsUnit ((f.derivative.eval b₀).coeff 0) →
    HasPosSupport (f.eval b₀) → ∃! b : TeichmullerSeries p e R, HasNonnegSupport b ∧ HasPosSupport (b - b₀) ∧ f.eval b = 0

def MapPreservesOrderAndSingle : Prop :=
  ∀ (p : ℕ) (e : ℝ) (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R') (x : TeichmullerSeries p e R),
    (∀ g, (∀ h < g, x.coeff h = 0) → ∀ h < g, (map f x).coeff h = 0) ∧ ∀ (g : ℝ) (a : R), map f (single g a : TeichmullerSeries p e R) = single g (f a)

def NormPrimeMulLt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x : TeichmullerSeries p e κ),
    x ≠ 0 → ‖(p : TeichmullerSeries p e κ) * x‖ < ‖x‖

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
