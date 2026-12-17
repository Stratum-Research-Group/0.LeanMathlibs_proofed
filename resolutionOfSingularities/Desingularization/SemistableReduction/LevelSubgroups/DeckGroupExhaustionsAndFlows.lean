import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.AffinoidCurveData
import Desingularization.SemistableReduction.LevelSubgroups.EchelonBasesAndCanonicalSubgroups
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

noncomputable def evalCoeffField {P : Type u} [NormedField P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)
    (G : MvPolynomial (Fin M) K') : P := MvPolynomial.eval₂ K'.subtype x G

structure FrameSetting (k : Type u) [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (p : ℕ) [Fact p.Prime] [CharP P p] (η : K →ₐ[k] P) (j : ℕ) where
  big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P
  P₀ : Subfield P
  K' : Subfield P
  N : Subfield P
  AA : Subring P
  scal : IsPerfectFullValueGroup p P₀
  P₀_k : ∀ c : k, algebraMap k P c ∈ P₀
  le₁ : P₀ ≤ K'
  le₂ : AA ≤ N.toSubring
  hL : ∀ g, η g ∈ AA
  closedN : IsClosed (N : Set P)
  sph : Desingularization.AbsorbingWords.SphericallyComplete K'
  tens : ∀ D, HasTensorNorm (iterateFrobeniusImage p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (iterateFrobeniusImage p D N)
  u : Fin j → K'
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u
  bigN : HasGaussPoints k (N : Set P)
  small : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.mk N < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  const : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ K', ‖η g ^ p ^ e - c‖ < ‖η g‖ ^ p ^ e
  M : ℕ
  h : Fin M → K
  A : Matrix (Fin M) (Fin M) P
  A_mem : ∀ a l, A a l ∈ K'
  diag : ∀ a, A a a ∈ P₀ ∧ A a a ≠ 0
  tri : IsLowerTriangular A
  x : Fin M → P
  x_eq : ∀ a, x a = ∑ l, A a l * η (h l)
  orth : ∀ c : Fin M → P, (∀ a, c a ∈ K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * x b‖
  aff : IsAffinoidPresentation K' AA x
  I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
  I_eq : ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧ ‖evalCoeffField K' x G‖ < 1
  OO : Type u
  [instNormedCommRingAmbientRing : NormedCommRing OO]
  [uO : IsUltrametricDist OO]
  [cO : CompleteSpace OO]
  O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  O_eq : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f
  jA : AA →+* OO
  jO : O →+* OO
  taylor : K' →+* O
  constantCoeff_taylor : ∀ g : K', constantCoeff (taylor g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = g
  taylor_baseCoords : ∀ i, (taylor (u i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C ((u i : K') : P) + X i
  norm_coeff_taylor_le : ∀ (g : K') I, ‖coeff I (taylor g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖g‖
  compat : ∀ g : K', jA ⟨g, aff.2.2.1 g.2⟩ = jO (taylor g)
  orthO : ∀ (s : ℕ) (m : Fin s → AA), (∀ i, ‖(m i : P)‖ ≤ 1) →
    (∀ c : Fin s → P, (∀ i, c i ∈ K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * m i‖) →
    ∀ (c : Fin s → O) (ρ : ℝ), 0 ≤ ρ → (‖∑ i, jO (c i) * jA (m i)‖ ≤ ρ ↔ ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ρ)
  dense : ∀ (f : OO) (ε : ℝ), 0 < ε → ∃ (s : ℕ) (c : Fin s → O) (g : Fin s → K),
    ‖f - ∑ i, jO (c i) * jA ⟨η (g i), hL _⟩‖ < ε

attribute [instance] FrameSetting.instNormedCommRingAmbientRing FrameSetting.uO FrameSetting.cO

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def FrameSetting.IsInducedAction (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  (∀ f, ‖H f‖ = ‖f‖) ∧ (∀ g, H (U.jA ⟨η g, U.hL g⟩) = U.jA ⟨η g, U.hL g⟩) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧
  (∀ i, constantCoeff (σ i) = 0) ∧
  ∀ c c' : U.O, (c' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst σ (map (h : P →+* P) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) → H (U.jO c) = U.jO c'

def FrameSetting.ActsSatisfying (Y : (P ≃ₐ[k] P) → (U.OO ≃+* U.OO) → Prop) : Prop :=
  ∀ h : P ≃ₐ[k] P, IsIsometryFixing (η.fieldRange : Set P) h → ∃ H σ, U.IsInducedAction h H σ ∧ Y h H

def FrameSetting.MapsUnitBallIntoBoundedSpan (CC : Subring P) (H : U.OO ≃+* U.OO) : Prop :=
  ∀ y : U.AA, (y : P) ∈ CC → ‖(y : P)‖ ≤ 1 → ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
    (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ (m i : P) ∈ CC ∧ ‖(m i : P)‖ ≤ 1) ∧
    ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1

def FrameSetting.ResiduePointsCountable : Prop := ∃ S : Set (Fin U.M → P), S.Countable ∧ ∀ y : U.AA →+* P, IsBoundedCloseToInclusion U.K' U.AA y →
  Desingularization.NonarchimedeanAnalysis.DistLtOne (fun g => η g) (fun g => y ⟨η g, U.hL g⟩) → ∃ z ∈ S, ∀ a, ‖y ⟨U.x a, (U.aff.1 a).1⟩ - z a‖ < 1

structure ApproxSubring where
  subring : Subring P
  le : subring ≤ U.AA
  closed : IsClosed (subring : Set P)
  hL : ∀ g, η g ∈ subring
  ι : U.K' →+* P
  ι_mem : ∀ g, ι g ∈ subring
  ι_near : ∃ c : ℝ, c < 1 ∧ ∀ g : U.K', ‖ι g - g‖ ≤ c * ‖g‖
  int : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ subring ∧ ‖f.coeff i‖ ≤ 1) ∧ f.eval (U.x a) = 0
  Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
  Cb_eq : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin U.M) U.K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb ∧
    ∃ y ∈ subring, ‖evalCoeffField U.K' U.x G - y‖ < 1

structure ApproxSubringWithCurve extends ApproxSubring U where
  nn : NullArcsHaveConstantResidue η (ι.fieldRange : Set P) subring
  curve : ∃ N₀, ∀ F : WeightEchelonBasis U.I Cb, N₀ ≤ F.N → ¬ UnipotentFrames.IsWound F.boundedRelations
  act : U.ActsSatisfying fun _ H => U.MapsUnitBallIntoBoundedSpan subring H

structure IsDeckGroup (E : Subgroup (U.AA ≃+* U.AA)) : Prop where
  iso : ∀ δ ∈ E, ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  apply_embedding : ∀ δ ∈ E, ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩
  base : ∀ δ ∈ E, ∃ c : ℝ, c < 1 ∧ ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖
  free : ∀ δ ∈ E, δ ≠ 1 → ∃ (s : ℕ) (a b : Fin s → U.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
    ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1

def FrameSetting.IsContractingExtension (δ : U.AA ≃+* U.AA) (Δ : U.OO ≃+* U.OO) : Prop :=
  (∀ f, ‖Δ f‖ = ‖f‖) ∧ (∀ y, Δ (U.jA y) = U.jA (δ y)) ∧
  ∃ c : ℝ, c < 1 ∧ ∀ f : U.O, ∃ f' : U.O, Δ (U.jO f) = U.jO f' ∧
    Desingularization.NonarchimedeanAnalysis.supNorm ((f' - f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ c * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

structure DeckGroupExhaustion where
  Γ : Subgroup (U.AA ≃+* U.AA)
  E : ℕ → Subgroup (U.AA ≃+* U.AA)
  grp : IsDeckGroup U Γ
  inf : (Γ : Set (U.AA ≃+* U.AA)).Infinite
  fin : ∀ n, (E n : Set (U.AA ≃+* U.AA)).Finite
  mono : Monotone E
  le : ∀ n, E n ≤ Γ
  cover : ∀ δ ∈ Γ, ∃ n, δ ∈ E n
  normal : ∀ n, ∀ γ ∈ Γ, ∀ δ ∈ E n, γ * δ * γ⁻¹ ∈ E n
  act : U.ActsSatisfying fun _ H => ∀ n, ∀ δ ∈ E n, ∃ δ' ∈ E n, ∃ Δ Δ', U.IsContractingExtension δ Δ ∧ U.IsContractingExtension δ' Δ' ∧
    ∀ f, Δ (H f) = H (Δ' f)

structure FormalGaFlow where
  ψ : U.AA →+* PowerSeries P
  mem : ∀ y n, PowerSeries.coeff n (ψ y) ∈ U.AA ∧ ‖PowerSeries.coeff n (ψ y)‖ ≤ ‖(y : P)‖
  zero : ∀ y, PowerSeries.coeff 0 (ψ y) = y
  iter : ∀ y l m, PowerSeries.coeff l (ψ ⟨_, (mem y m).1⟩) =
    ((l + m).choose l : P) * PowerSeries.coeff (l + m) (ψ y)
  flow_embedding : ∀ g, ψ ⟨η g, U.hL g⟩ = PowerSeries.C (η g)
  base : ∀ y : U.AA, (y : P) ∈ U.K' → ∀ n, 0 < n → PowerSeries.coeff n (ψ y) ∈ U.K' ∧
    (y ≠ 0 → ‖PowerSeries.coeff n (ψ y)‖ < ‖(y : P)‖)
  β : Fin j → U.K'
  i₀ : Fin j
  pb : ∀ y : U.K', ∃ c : (Fin j → Fin p) → U.K', y = ∑ I, basisMonomial β I * c I ^ p
  β_L : ∀ i, i ≠ i₀ → (β i : P) ∈ η.fieldRange
  s : K
  lam : P
  lam_mem : lam ∈ U.P₀ ∧ lam ≠ 0
  b : U.AA
  b_eq : lam * (b : P) = η s - β i₀
  b_le : ‖(b : P)‖ ≤ 1
  b_mov : ψ b = PowerSeries.C (b : P) + PowerSeries.X
  act : U.ActsSatisfying fun _ H => H (U.jO (U.taylor (β i₀) - algebraMap P U.O (β i₀))) =
    U.jO (U.taylor (β i₀) - algebraMap P U.O (β i₀))
  nn : ∀ (N : ℕ) (CC : Subring P), CC ≤ U.AA → (∀ g, η g ∈ CC) → (∀ y : U.AA, (y : P) ^ p ^ N ∈ CC) →
    NullArcsHaveConstantResidue η {z | ∃ c ∈ U.K', z = c ^ p ^ N} CC
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ForallSetting (Y : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] {η : K →ₐ[k] P} {j : ℕ}, Valuation K ℝ≥0 → FrameSetting k p η j → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (j : ℕ) (U : FrameSetting k p η j), (∀ g, ‖η g‖ = v g) → Y v U

def ApproxSubringIsAffinoid : Prop := ForallSetting k p fun {_ P _ _ _ _ _ _ _ _} _ U => ∀ G : ApproxSubring U,
  IsClosed (G.ι.fieldRange : Set P) ∧ Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (⟨G.ι (U.u i), ⟨_, rfl⟩⟩ : G.ι.fieldRange)) ∧
  U.P₀ ≤ G.ι.fieldRange ∧ (∀ a, IsIntegral G.Cb (MvPolynomial.X a : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))) ∧
  (∃ (r : ℕ) (a : Fin r → P), IsAffinoidPresentation G.ι.fieldRange G.subring a) ∧
  (∀ x : G.subring →+* P, IsBoundedCloseToInclusion G.ι.fieldRange G.subring x → ∃ x' : U.AA →+* P, IsBoundedCloseToInclusion U.K' U.AA x' ∧
    ∀ y : G.subring, x' ⟨y, G.le y.2⟩ = x y) ∧
  ∀ x' : U.AA →+* P, IsBoundedCloseToInclusion U.K' U.AA x' → IsBoundedCloseToInclusion G.ι.fieldRange G.subring (x'.comp (Subring.inclusion G.le))

def ActsOnGoodPoints : Prop := ForallSetting k p fun {_ P _ _ _ _ _ _ η j} _ U =>
  ∀ (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsIsometryFixing (η.fieldRange : Set P) h →
    U.IsInducedAction h H σ →
    (∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
      ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
      ‖h y - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i‖ < 1) ∧
    ∀ x : U.AA →+* P, IsBoundedCloseToInclusion U.K' U.AA x → ∃ x' : U.AA →+* P, IsBoundedCloseToInclusion U.K' U.AA x' ∧
      (∀ g, x' ⟨η g, U.hL g⟩ = h (x ⟨η g, U.hL g⟩)) ∧
      ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
        ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
        ‖h (x y) - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * x' (m i)‖ < 1

def ExistsResidueTransitionMatrix : Prop := ForallSetting k p fun {_ P _ _ _ _ _ _ η j} _ U =>
  ∃ (E : Type u) (_ : Field E) (red : U.O → E) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E),
    (∀ c c' : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →
      red (c + c') = red c + red c' ∧ red (c * c') = red c * red c' ∧ (red c = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1)) ∧
    (∀ (a : (NormedField.valuation (K := U.K')).valuationSubring),
      φ₁ (IsLocalRing.residue _ a) = red (U.taylor a)) ∧
    (∃ ub : Fin j → Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', UnipotentFrames.IsPBasis p ub ∧ UnipotentFrames.IsPBasis p (fun i => φ₁ (ub i)) ∧
      ∀ (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsIsometryFixing (η.fieldRange : Set P) h →
        U.IsInducedAction h H σ → ∃ (φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (Θ : Matrix (Fin U.M) (Fin U.M) U.O),
          UnipotentFrames.IsPBasis p (fun i => φ₂ (ub i)) ∧
          (∀ (a : (NormedField.valuation (K := U.K')).valuationSubring) (c : U.O),
            U.jO c = H (U.jO (U.taylor a)) → φ₂ (IsLocalRing.residue _ a) = red c) ∧
          (∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖a‖) ∧
          IsLowerTriangular Θ ∧ (∀ a l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Θ a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
          (∀ a, (Θ a a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (h (U.A a a) / U.A a a)) ∧
          ∀ a, H (U.jA ⟨U.x a, (U.aff.1 a).1⟩) = ∑ l, U.jO (Θ a l) * U.jA ⟨U.x l, (U.aff.1 l).1⟩) ∧
    ∀ (G : MvPolynomial (Fin U.M) U.O), (∀ α, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((G.coeff α : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) →
      ∀ Gb : MvPolynomial (Fin U.M) E, (∀ α, Gb.coeff α = red (G.coeff α)) →
      (‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
        Gb ∈ U.I.map (MvPolynomial.map φ₁))

def ApproxSubringNullArcsOfCountable : Prop := ForallSetting k p fun {_ P _ _ _ _ _ _ η _} _ U => U.ResiduePointsCountable → ∀ G : ApproxSubring U,
  NullArcsHaveConstantResidue η (G.ι.fieldRange : Set P) G.subring
def NonemptySettingOfApproxSubringWithCurve : Prop := ForallSetting k p fun {K _ _ _ _ _ _ _ _ _} v U => Nonempty (ApproxSubringWithCurve U) → Nonempty (ValuedCurveSetting k K v p)
def ApproxSubringWithCurveOfDeckGroupExhaustion : Prop := ForallSetting k p fun _ U => U.ResiduePointsCountable → Nonempty (DeckGroupExhaustion U) → Nonempty (ApproxSubringWithCurve U)
def ApproxSubringWithCurveOfFormalGaFlow : Prop := ForallSetting k p fun _ U => Nonempty (FormalGaFlow U) → Nonempty (ApproxSubringWithCurve U)
def ApproxSubringWithCurveOfNotWound : Prop := ForallSetting k p fun _ U => U.ResiduePointsCountable → U.ActsSatisfying (fun _ _ => True) →
  ∀ J : Set (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')), Ideal.span J = U.I → ¬ UnipotentFrames.IsWound J → Nonempty (ApproxSubringWithCurve U)

end Desingularization.SemistableReduction.AnalyticFrames
