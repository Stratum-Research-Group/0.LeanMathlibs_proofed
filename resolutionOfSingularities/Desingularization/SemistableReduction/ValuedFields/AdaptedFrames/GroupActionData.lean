import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ReductionSetup
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoordinateFrame
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GlobalFrames
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

noncomputable def evalAtField {P : Type u} [NormedField P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)
    (G : MvPolynomial (Fin M) K') : P := MvPolynomial.eval₂ K'.subtype x G

structure UnitData (k : Type u) [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (p : ℕ) [Fact p.Prime] [CharP P p] (η : K →ₐ[k] P) (j : ℕ) where
  big : LargeAction k P
  P₀ : Subfield P
  K' : Subfield P
  N : Subfield P
  AA : Subring P
  scal : scalar p P₀
  P₀_k : ∀ c : k, algebraMap k P c ∈ P₀
  le₁ : P₀ ≤ K'
  le₂ : AA ≤ N.toSubring
  hL : ∀ g, η g ∈ AA
  closedN : IsClosed (N : Set P)
  sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K'
  tens : ∀ D, TensorIso (power p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (power p D N)
  u : Fin j → K'
  opb : IsOrthogonalBasis p u
  bigN : IsLargeBound k (N : Set P)
  small : Cardinal.aleph0 < Cardinal.mk (residue P) ∧ Cardinal.mk N < Cardinal.mk (residue P)
  const : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ K', ‖η g ^ p ^ e - c‖ < ‖η g‖ ^ p ^ e
  M : ℕ
  h : Fin M → K
  A : Matrix (Fin M) (Fin M) P
  A_mem : ∀ a l, A a l ∈ K'
  diag : ∀ a, A a a ∈ P₀ ∧ A a a ≠ 0
  tri : IsTriangular A
  x : Fin M → P
  x_eq : ∀ a, x a = ∑ l, A a l * η (h l)
  orth : ∀ c : Fin M → P, (∀ a, c a ∈ K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * x b‖
  aff : AffineChart K' AA x
  I : Ideal (MvPolynomial (Fin M) (residue K'))
  I_eq : ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin M) K', reduction (G : MvPowerSeries (Fin M) K') Gb ∧ ‖evalAtField K' x G‖ < 1
  OO : Type u
  [instNormedRingSubring : NormedCommRing OO]
  [uO : IsUltrametricDist OO]
  [cO : CompleteSpace OO]
  O : Subalgebra P (series j P)
  O_eq : ∀ f, f ∈ O ↔ IsBounded f
  jA : AA →+* OO
  jO : O →+* OO
  taylorExpansion : K' →+* O
  taylorExpansion_coeff : ∀ g : K', constantCoeff (taylorExpansion g : series j P) = g
  taylorExpansion_unit : ∀ i, (taylorExpansion (u i) : series j P) = C ((u i : K') : P) + X i
  taylorExpansion_le : ∀ (g : K') I, ‖coeff I (taylorExpansion g : series j P)‖ ≤ ‖g‖
  compat : ∀ g : K', jA ⟨g, aff.2.2.1 g.2⟩ = jO (taylorExpansion g)
  orthO : ∀ (s : ℕ) (m : Fin s → AA), (∀ i, ‖(m i : P)‖ ≤ 1) →
    (∀ c : Fin s → P, (∀ i, c i ∈ K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * m i‖) →
    ∀ (c : Fin s → O) (ρ : ℝ), 0 ≤ ρ → (‖∑ i, jO (c i) * jA (m i)‖ ≤ ρ ↔ ∀ i, supNorm (c i : series j P) ≤ ρ)
  dense : ∀ (f : OO) (ε : ℝ), 0 < ε → ∃ (s : ℕ) (c : Fin s → O) (g : Fin s → K),
    ‖f - ∑ i, jO (c i) * jA ⟨η (g i), hL _⟩‖ < ε

attribute [instance] UnitData.instNormedRingSubring UnitData.uO UnitData.cO

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def UnitData.IsAction (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → series j P) : Prop :=
  (∀ f, ‖H f‖ = ‖f‖) ∧ (∀ g, H (U.jA ⟨η g, U.hL g⟩) = U.jA ⟨η g, U.hL g⟩) ∧ IsAutomorphism σ ∧
  (∀ i, constantCoeff (σ i) = 0) ∧
  ∀ c c' : U.O, (c' : series j P) = subst σ (map (h : P →+* P) (c : series j P)) → H (U.jO c) = U.jO c'

def UnitData.ActsOn (Y : (P ≃ₐ[k] P) → (U.OO ≃+* U.OO) → Prop) : Prop :=
  ∀ h : P ≃ₐ[k] P, IsIsoOver (η.fieldRange : Set P) h → ∃ H σ, U.IsAction h H σ ∧ Y h H

def UnitData.stabilizer (CC : Subring P) (H : U.OO ≃+* U.OO) : Prop :=
  ∀ y : U.AA, (y : P) ∈ CC → ‖(y : P)‖ ≤ 1 → ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
    (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c i : series j P) ∧ (m i : P) ∈ CC ∧ ‖(m i : P)‖ ≤ 1) ∧
    ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1

def UnitData.count : Prop := ∃ S : Set (Fin U.M → P), S.Countable ∧ ∀ y : U.AA →+* P, IsGoodReduction U.K' U.AA y →
  IsNear (fun g => η g) (fun g => y ⟨η g, U.hL g⟩) → ∃ z ∈ S, ∀ a, ‖y ⟨U.x a, (U.aff.1 a).1⟩ - z a‖ < 1

structure CurveData where
  C : Subring P
  le : C ≤ U.AA
  closed : IsClosed (C : Set P)
  hL : ∀ g, η g ∈ C
  ι : U.K' →+* P
  ι_mem : ∀ g, ι g ∈ C
  ι_near : ∃ c : ℝ, c < 1 ∧ ∀ g : U.K', ‖ι g - g‖ ≤ c * ‖g‖
  int : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ C ∧ ‖f.coeff i‖ ≤ 1) ∧ f.eval (U.x a) = 0
  Cb : Subalgebra (residue U.K') (MvPolynomial (Fin U.M) (residue U.K'))
  Cb_eq : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin U.M) U.K', reduction (G : MvPowerSeries (Fin U.M) U.K') Gb ∧
    ∃ y ∈ C, ‖evalAtField U.K' U.x G - y‖ < 1

structure CurveActionData extends CurveData U where
  nn : IsNonneg η (ι.fieldRange : Set P) C
  curve : ∃ N₀, ∀ F : CoordinateFrame U.I Cb, N₀ ≤ F.N → ¬ DimensionThree.IsWound F.ideal
  act : U.ActsOn fun _ H => U.stabilizer C H

structure DeckGroup (E : Subgroup (U.AA ≃+* U.AA)) : Prop where
  iso : ∀ δ ∈ E, ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  invariant : ∀ δ ∈ E, ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩
  base : ∀ δ ∈ E, ∃ c : ℝ, c < 1 ∧ ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖
  free : ∀ δ ∈ E, δ ≠ 1 → ∃ (s : ℕ) (a b : Fin s → U.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
    ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1

def UnitData.IsExtension (δ : U.AA ≃+* U.AA) (Δ : U.OO ≃+* U.OO) : Prop :=
  (∀ f, ‖Δ f‖ = ‖f‖) ∧ (∀ y, Δ (U.jA y) = U.jA (δ y)) ∧
  ∃ c : ℝ, c < 1 ∧ ∀ f : U.O, ∃ f' : U.O, Δ (U.jO f) = U.jO f' ∧
    supNorm ((f' - f : U.O) : series j P) ≤ c * supNorm (f : series j P)

structure GroupActionData where
  Γ : Subgroup (U.AA ≃+* U.AA)
  E : ℕ → Subgroup (U.AA ≃+* U.AA)
  grp : DeckGroup U Γ
  inf : (Γ : Set (U.AA ≃+* U.AA)).Infinite
  fin : ∀ n, (E n : Set (U.AA ≃+* U.AA)).Finite
  mono : Monotone E
  le : ∀ n, E n ≤ Γ
  cover : ∀ δ ∈ Γ, ∃ n, δ ∈ E n
  normal : ∀ n, ∀ γ ∈ Γ, ∀ δ ∈ E n, γ * δ * γ⁻¹ ∈ E n
  act : U.ActsOn fun _ H => ∀ n, ∀ δ ∈ E n, ∃ δ' ∈ E n, ∃ Δ Δ', U.IsExtension δ Δ ∧ U.IsExtension δ' Δ' ∧
    ∀ f, Δ (H f) = H (Δ' f)

structure EquivariantData where
  ψ : U.AA →+* PowerSeries P
  mem : ∀ y n, PowerSeries.coeff n (ψ y) ∈ U.AA ∧ ‖PowerSeries.coeff n (ψ y)‖ ≤ ‖(y : P)‖
  zero : ∀ y, PowerSeries.coeff 0 (ψ y) = y
  iter : ∀ y l m, PowerSeries.coeff l (ψ ⟨_, (mem y m).1⟩) =
    ((l + m).choose l : P) * PowerSeries.coeff (l + m) (ψ y)
  invariant : ∀ g, ψ ⟨η g, U.hL g⟩ = PowerSeries.C (η g)
  base : ∀ y : U.AA, (y : P) ∈ U.K' → ∀ n, 0 < n → PowerSeries.coeff n (ψ y) ∈ U.K' ∧
    (y ≠ 0 → ‖PowerSeries.coeff n (ψ y)‖ < ‖(y : P)‖)
  β : Fin j → U.K'
  i₀ : Fin j
  pb : ∀ y : U.K', ∃ c : (Fin j → Fin p) → U.K', y = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial β I * c I ^ p
  β_L : ∀ i, i ≠ i₀ → (β i : P) ∈ η.fieldRange
  s : K
  lam : P
  lam_mem : lam ∈ U.P₀ ∧ lam ≠ 0
  b : U.AA
  b_eq : lam * (b : P) = η s - β i₀
  b_le : ‖(b : P)‖ ≤ 1
  b_mov : ψ b = PowerSeries.C (b : P) + PowerSeries.X
  act : U.ActsOn fun _ H => H (U.jO (U.taylorExpansion (β i₀) - algebraMap P U.O (β i₀))) =
    U.jO (U.taylorExpansion (β i₀) - algebraMap P U.O (β i₀))
  nn : ∀ (N : ℕ) (CC : Subring P), CC ≤ U.AA → (∀ g, η g ∈ CC) → (∀ y : U.AA, (y : P) ^ p ^ N ∈ CC) →
    IsNonneg η {z | ∃ c ∈ U.K', z = c ^ p ^ N} CC
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def AllUnitData (Y : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] {η : K →ₐ[k] P} {j : ℕ}, Valuation K ℝ≥0 → UnitData k p η j → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (j : ℕ) (U : UnitData k p η j), (∀ g, ‖η g‖ = v g) → Y v U

def IsAffineCurveData : Prop := AllUnitData k p fun {_ P _ _ _ _ _ _ _ _} _ U => ∀ G : CurveData U,
  IsClosed (G.ι.fieldRange : Set P) ∧ IsOrthogonalBasis p (fun i => (⟨G.ι (U.u i), ⟨_, rfl⟩⟩ : G.ι.fieldRange)) ∧
  U.P₀ ≤ G.ι.fieldRange ∧ (∀ a, _root_.IsIntegral G.Cb (MvPolynomial.X a : MvPolynomial (Fin U.M) (residue U.K'))) ∧
  (∃ (r : ℕ) (a : Fin r → P), AffineChart G.ι.fieldRange G.C a) ∧
  (∀ x : G.C →+* P, IsGoodReduction G.ι.fieldRange G.C x → ∃ x' : U.AA →+* P, IsGoodReduction U.K' U.AA x' ∧
    ∀ y : G.C, x' ⟨y, G.le y.2⟩ = x y) ∧
  ∀ x' : U.AA →+* P, IsGoodReduction U.K' U.AA x' → IsGoodReduction G.ι.fieldRange G.C (x'.comp (Subring.inclusion G.le))

def unitAction : Prop := AllUnitData k p fun {_ P _ _ _ _ _ _ η j} _ U =>
  ∀ (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → series j P), IsIsoOver (η.fieldRange : Set P) h →
    U.IsAction h H σ →
    (∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c i : series j P) ∧ ‖(m i : P)‖ ≤ 1) →
      ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
      ‖h y - ∑ i, constantCoeff (c i : series j P) * m i‖ < 1) ∧
    ∀ x : U.AA →+* P, IsGoodReduction U.K' U.AA x → ∃ x' : U.AA →+* P, IsGoodReduction U.K' U.AA x' ∧
      (∀ g, x' ⟨η g, U.hL g⟩ = h (x ⟨η g, U.hL g⟩)) ∧
      ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c i : series j P) ∧ ‖(m i : P)‖ ≤ 1) →
        ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
        ‖h (x y) - ∑ i, constantCoeff (c i : series j P) * x' (m i)‖ < 1

def transitionMap : Prop := AllUnitData k p fun {_ P _ _ _ _ _ _ η j} _ U =>
  ∃ (E : Type u) (_ : Field E) (red : U.O → E) (φ₁ : residue U.K' →+* E),
    (∀ c c' : U.O, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c : series j P) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c' : series j P) →
      red (c + c') = red c + red c' ∧ red (c * c') = red c * red c' ∧ (red c = 0 ↔ supNorm (c : series j P) < 1)) ∧
    (∀ (a : (NormedField.valuation (K := U.K')).valuationSubring),
      φ₁ (IsLocalRing.residue _ a) = red (U.taylorExpansion a)) ∧
    (∃ ub : Fin j → residue U.K', DimensionThree.IsPullback p ub ∧ DimensionThree.IsPullback p (fun i => φ₁ (ub i)) ∧
      ∀ (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → series j P), IsIsoOver (η.fieldRange : Set P) h →
        U.IsAction h H σ → ∃ (φ₂ : residue U.K' →+* E) (Θ : Matrix (Fin U.M) (Fin U.M) U.O),
          DimensionThree.IsPullback p (fun i => φ₂ (ub i)) ∧
          (∀ (a : (NormedField.valuation (K := U.K')).valuationSubring) (c : U.O),
            U.jO c = H (U.jO (U.taylorExpansion a)) → φ₂ (IsLocalRing.residue _ a) = red c) ∧
          (∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylorExpansion a)) ∧ supNorm (c : series j P) = ‖a‖) ∧
          IsTriangular Θ ∧ (∀ a l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Θ a l : series j P)) ∧
          (∀ a, (Θ a a : series j P) = C (h (U.A a a) / U.A a a)) ∧
          ∀ a, H (U.jA ⟨U.x a, (U.aff.1 a).1⟩) = ∑ l, U.jO (Θ a l) * U.jA ⟨U.x l, (U.aff.1 l).1⟩) ∧
    ∀ (G : MvPolynomial (Fin U.M) U.O), (∀ α, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral ((G.coeff α : U.O) : series j P)) →
      ∀ Gb : MvPolynomial (Fin U.M) E, (∀ α, Gb.coeff α = red (G.coeff α)) →
      (‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
        Gb ∈ U.I.map (MvPolynomial.map φ₁))

def countNonneg : Prop := AllUnitData k p fun {_ P _ _ _ _ _ _ η _} _ U => U.count → ∀ G : CurveData U,
  IsNonneg η (G.ι.fieldRange : Set P) G.C
def orthogonalBasisDataOfCurveAction : Prop := AllUnitData k p fun {K _ _ _ _ _ _ _ _ _} v U => Nonempty (CurveActionData U) → Nonempty (ReductionSetup k K v p)
def curveActionDataOfGroupAction : Prop := AllUnitData k p fun _ U => U.count → Nonempty (GroupActionData U) → Nonempty (CurveActionData U)
def curveActionDataOfEquivariant : Prop := AllUnitData k p fun _ U => Nonempty (EquivariantData U) → Nonempty (CurveActionData U)
def curveActionDataOfDeckGroup : Prop := AllUnitData k p fun _ U => U.count → U.ActsOn (fun _ _ => True) →
  ∀ J : Set (MvPolynomial (Fin U.M) (residue U.K')), Ideal.span J = U.I → ¬ DimensionThree.IsWound J → Nonempty (CurveActionData U)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
