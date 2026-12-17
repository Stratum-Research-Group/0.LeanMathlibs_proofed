import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.CoefficientArithmeticDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

def SphericallyComplete (F : Type*) [PseudoMetricSpace F] : Prop :=
  ∀ S : Set (F × ℝ), S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty) →
    (⋂ a ∈ S, Metric.closedBall a.1 a.2).Nonempty

def SphericallyCompleteOpen (F : Type*) [PseudoMetricSpace F] : Prop :=
  ∀ S : Set (F × ℝ), S.Nonempty → (∀ a ∈ S, 0 < a.2) →
    (∀ a ∈ S, ∀ b ∈ S, (Metric.ball a.1 a.2 ∩ Metric.ball b.1 b.2).Nonempty) →
    (⋂ a ∈ S, Metric.ball a.1 a.2).Nonempty

def SphericallyCompleteOpenOfClosed : Prop :=
  ∀ (F : Type u) [PseudoMetricSpace F] [IsUltrametricDist F], SphericallyComplete F → SphericallyCompleteOpen F

def IsFieldOfField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [RingModel p e κ], IsField (TeichmullerSeries p e κ)

def ExistsNormedFieldStructure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p], Nonempty (NormedFieldModel p e κ)

def IsUltrametricDistOfField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ],
    IsUltrametricDist (TeichmullerSeries p e κ)

def ResidueCoeffZeroRingHom : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ],
    (∀ x y : TeichmullerSeries p e κ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (x + y).coeff 0 = x.coeff 0 + y.coeff 0 ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0) ∧
    (∀ x : TeichmullerSeries p e κ, ‖x‖ ≤ 1 → (x.coeff 0 = 0 ↔ ‖x‖ < 1)) ∧ (1 : TeichmullerSeries p e κ).coeff 0 = 1 ∧ ∀ a : κ, (teichmuller a : TeichmullerSeries p e κ).coeff 0 = a

def SphericallyCompleteOfField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ],
    SphericallyComplete (TeichmullerSeries p e κ)

def CompleteSpaceOfField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ],
    CompleteSpace (TeichmullerSeries p e κ)

def IsAlgClosedOfSphericallyCompleteNormSurjective : Prop :=
  ∀ (F : Type u) [NormedField F] [IsUltrametricDist F], SphericallyComplete F → (∀ r : ℝ, 0 < r → ∃ x : F, ‖x‖ = r) →
    (∀ f : Polynomial F, f.Monic → 0 < f.natDegree → (∀ i, ‖f.coeff i‖ ≤ 1) → ∃ x : F, ‖x‖ ≤ 1 ∧ ‖f.eval x‖ < 1) → IsAlgClosed F

def IsAlgClosedOfSphericallyCompleteDivisible : Prop :=
  ∀ (F : Type u) [NormedField F] [IsUltrametricDist F], SphericallyComplete F → (∀ x : F, x ≠ 0 → ∀ n : ℕ, 0 < n → ∃ y : F, ‖y‖ ^ n = ‖x‖) →
    (∀ f : Polynomial F, f.Monic → 0 < f.natDegree → (∀ i, ‖f.coeff i‖ ≤ 1) → ∃ x : F, ‖x‖ ≤ 1 ∧ ‖f.eval x‖ < 1) → IsAlgClosed F

theorem isAlgClosedOfSphericallyCompleteNormSurjective_of_divisible (h : IsAlgClosedOfSphericallyCompleteDivisible.{u}) : IsAlgClosedOfSphericallyCompleteNormSurjective.{u} := fun F _ _ hs hn hr =>
  h F hs (fun x hx n hn0 => by
    obtain ⟨y, hy⟩ := hn (‖x‖ ^ ((n : ℝ)⁻¹)) (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _)
    exact ⟨y, by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x), inv_mul_cancel₀ (by exact_mod_cast hn0.ne'), Real.rpow_one]⟩) hr

def IsAlgClosedOfIsAlgClosed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [IsAlgClosed κ] [NormedFieldModel p e κ],
    IsAlgClosed (TeichmullerSeries p e κ)

def ExistsSubringCoeffSupportSet : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (G : AddSubgroup ℝ) (A : Subring R), e ∈ G → (∀ a ∈ A, ∃ b ∈ A, b ^ p = a) →
    ∃ S : Subring (TeichmullerSeries p e R), (S : Set (TeichmullerSeries p e R)) = coeffSupportSet G A

def ExistsSubfieldCoeffSupportSet : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (G : AddSubgroup ℝ) (A : Subfield κ), e ∈ G → (∀ a ∈ A, ∃ b ∈ A, b ^ p = a) →
    ∃ S : Subfield (TeichmullerSeries p e κ), (S : Set (TeichmullerSeries p e κ)) = coeffSupportSet G A.toSubring

def SubfieldIsAlgClosedSphericallyComplete : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (G : AddSubgroup ℝ) (A : Subfield κ) (S : Subfield (TeichmullerSeries p e κ)), e ∈ G → (∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g) →
    IsAlgClosed A → (S : Set (TeichmullerSeries p e κ)) = coeffSupportSet G A.toSubring → SphericallyComplete S ∧ SphericallyCompleteOpen S ∧ IsAlgClosed S

def SubfieldSphericallyComplete : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (G : AddSubgroup ℝ) (A : Subfield κ) (S : Subfield (TeichmullerSeries p e κ)), (S : Set (TeichmullerSeries p e κ)) = coeffSupportSet G A.toSubring → SphericallyComplete S ∧ SphericallyCompleteOpen S

def SubfieldIsAlgClosed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (G : AddSubgroup ℝ) (A : Subfield κ) (S : Subfield (TeichmullerSeries p e κ)), e ∈ G → (∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g) →
    IsAlgClosed A → (S : Set (TeichmullerSeries p e κ)) = coeffSupportSet G A.toSubring → IsAlgClosed S

theorem subfieldIsAlgClosedSphericallyComplete_of_isAlgClosed (hs : SubfieldSphericallyComplete.{u}) (ha : SubfieldIsAlgClosed.{u}) : SubfieldIsAlgClosedSphericallyComplete.{u} :=
  fun p _ e he κ _ _ _ _ G A S heG hdiv hA hS =>
    ⟨(hs p e he κ G A S hS).1, (hs p e he κ G A S hS).2, ha p e he κ G A S heG hdiv hA hS⟩

def SingleMemAndOrderLeadingCoeffMem : Prop :=
  ∀ (p : ℕ) (e : ℝ) (R : Type u) [CommRing R] (G : AddSubgroup ℝ) (A : Subring R),
    (∀ g ∈ G, ∀ a ∈ A, (single g a : TeichmullerSeries p e R) ∈ coeffSupportSet G A) ∧
    ∀ x ∈ (coeffSupportSet G A : Set (TeichmullerSeries p e R)), x.leadingCoeff ∈ A ∧ (x ≠ zeroSeries → x.order ∈ G ∧ x.leadingCoeff ≠ 0)

def NormMapEqAndMapSingle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ κ' : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    [Field κ'] [CharP κ' p] [PerfectRing κ' p] [NormedFieldModel p e κ'] (f : κ →+* κ'),
    (∀ x : TeichmullerSeries p e κ, ‖map f x‖ = ‖x‖) ∧ ∀ (g : ℝ) (a : κ), map f (single g a : TeichmullerSeries p e κ) = single g (f a)

def MemIffInvariantUnderAutOver : Prop :=
  ∀ (p : ℕ) (e : ℝ) (κ : Type u) [Field κ] [CharP κ p] [IsAlgClosed κ] (A : Subfield κ), (∀ a ∈ A, ∃ b ∈ A, b ^ p = a) →
    ∀ x : TeichmullerSeries p e κ, x ∈ coeffSupportSet ⊤ A.toSubring ↔ ∀ σ : κ ≃+* κ, (∀ a ∈ A, σ a = a) → map (σ : κ →+* κ) x = x

def ExistsNearestTruncOfNotMem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (A : Subring κ) (b : TeichmullerSeries p e κ), b ∉ coeffSupportSet ⊤ A →
    ∃ l : ℝ, b.coeff l ∉ A ∧ (∀ g < l, b.coeff g ∈ A) ∧ trunc b l ∈ coeffSupportSet ⊤ A ∧ ‖b - trunc b l‖ = Real.exp (-l) ∧
      ∀ c ∈ (coeffSupportSet ⊤ A : Set (TeichmullerSeries p e κ)), Real.exp (-l) ≤ ‖b - c‖

def NormSubLeIffTruncEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (x y : TeichmullerSeries p e κ) (l : ℝ), ‖x - trunc x l‖ ≤ Real.exp (-l) ∧ (‖x - y‖ ≤ Real.exp (-l) ↔ ∀ g < l, x.coeff g = y.coeff g) ∧
      (‖x - y‖ < Real.exp (-l) ↔ ∀ g ≤ l, x.coeff g = y.coeff g)

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
