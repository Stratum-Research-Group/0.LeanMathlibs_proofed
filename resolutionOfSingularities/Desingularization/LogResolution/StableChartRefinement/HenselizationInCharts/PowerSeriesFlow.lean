import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization

noncomputable abbrev normValuation (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Valuation Ω ℝ≥0 := NormedField.valuation

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def groupLawCoeff {Ω : Type u} [Field Ω] (c : Ω) (e e₁ e₂ : ℕ) : Ω :=
  MvPolynomial.coeff (Finsupp.single 0 e₁ + Finsupp.single 1 e₂)
    ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) ^ e)

noncomputable def expansionCoeff {L : IntermediateField k Ω} (τ : L →ₐ[k] PowerSeries L) (e : ℕ) (f : L) : Ω := ((PowerSeries.coeff e (τ f) : L) : Ω)

structure PowerSeriesFlow (L : IntermediateField k Ω) where
  τ : L →ₐ[k] PowerSeries L
  τ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  cap : ℝ≥0
  cap_pos : 0 < cap
  cap_lt : cap < 1
  Sg : Subalgebra k Ω
  Sg_aff : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ (normValuation Ω) L B ∧ (Sg : Set Ω) = centerLocalization (normValuation Ω) B
  Sg_co : ∀ (f : L) e, (f : Ω) ∈ Sg → expansionCoeff τ e f ∈ Sg
  D : ℕ
  tt : Fin D → L
  tt_mem : ∀ i, ((tt i : L) : Ω) ∈ Sg
  pb : ∀ f : L, ∃! c : (Fin D → Fin (ringExpChar Ω)) → L, f = ∑ I, (∏ i, tt i ^ (I i : ℕ)) * c I ^ ringExpChar Ω
  span : ∀ f : L, (f : Ω) ∈ Sg → ∃ c : (Fin D → Fin (ringExpChar Ω)) → L, (∀ I, ((c I : L) : Ω) ∈ Sg) ∧
    f = ∑ I, (∏ i, tt i ^ (I i : ℕ)) * c I ^ ringExpChar Ω
  poly : ∀ i, ∃ d, ∀ e, d < e → expansionCoeff τ e (tt i) = 0
  lawc : L
  law_le : ‖(lawc : Ω)‖ ≤ 1
  map_lawConst_eq_C : τ lawc = PowerSeries.C lawc
  law : ∀ (f : L) e₁ e₂, expansionCoeff τ e₂ (PowerSeries.coeff e₁ (τ f)) = ∑ e ∈ Finset.range (e₁ + e₂ + 1), expansionCoeff τ e f * groupLawCoeff (lawc : Ω) e e₁ e₂

variable {L : IntermediateField k Ω}

noncomputable def PowerSeriesFlow.coeff (A : PowerSeriesFlow L) (e : ℕ) (f : L) : Ω := expansionCoeff A.τ e f

def PowerSeriesFlow.IsNormNonincreasingOnDisc (A : PowerSeriesFlow L) (t : ℝ≥0) : Prop := ∀ (f : L) (e : ℕ), ‖A.coeff e f‖₊ * t ^ e ≤ ‖(f : Ω)‖₊

noncomputable def PowerSeriesFlow.radius (A : PowerSeriesFlow L) : ℝ≥0 := min A.cap (sSup {t | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t})

def PowerSeriesFlow.IsTightAt (A : PowerSeriesFlow L) (t : ℝ≥0) : Prop := ∃ (f : L) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖A.coeff e f‖₊ * t ^ e = ‖(f : Ω)‖₊

def IsFormalFlowAutomorphism {N : ℕ} {a : Fin N → Ω} (A : PowerSeriesFlow L) (z : Ω) (j : Fin N) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f : L, (f : Ω) ∈ A.Sg → HasSum (fun e => A.coeff e f * (z * a j) ^ e) (g f)) ∧
  ∀ f : L, (f : Ω) = z → A.τ f = PowerSeries.C f ∧ g z = z

def PowerSeriesFlow.IsLocalRingOfFiniteType (A : PowerSeriesFlow L) (κ : Subfield Ω) : Prop := ∃ B : Subalgebra k Ω, IsAffineModel κ (normValuation Ω) L B ∧ (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B

def PowerSeriesFlow.IsExtension (A : PowerSeriesFlow L) {L' : IntermediateField k Ω} (h : L ≤ L') (Z : Set Ω) (A' : PowerSeriesFlow L') : Prop :=
  A'.cap = A.cap ∧ (∀ (f : L) e, A'.coeff e (inclusion h f) = A.coeff e f) ∧ ∀ f : L', (f : Ω) ∈ Z → A'.τ f = PowerSeries.C f

def PowerSeriesFlow.IsTransport (A : PowerSeriesFlow L) {L' : IntermediateField k Ω} (Q : L →ₐ[k] Ω) (hQ : Q.fieldRange = L') (A' : PowerSeriesFlow L') : Prop :=
  A'.cap = A.cap ∧ ∀ (f : L) (f' : L') e, (f' : Ω) = Q f → A'.coeff e f' = Q ((PowerSeries.coeff e (A.τ f) : L))

def ScaledCoeffsMemCenterRing (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) : Prop :=
  (∀ f : L, (f : Ω) ∈ C.R → ∀ e, z ^ e * A.coeff e f ∈ C.R) ∧ ∀ i (f : L), (f : Ω) = C.x i → ∀ e, z ^ e * A.coeff e f / C.x i ∈ C.R

def ExistsScaledCoeffNormOne (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) : Prop :=
  ∃ (f : L) (e : ℕ), 0 < e ∧ (((f : Ω) ∈ C.R ∧ ‖z ^ e * A.coeff e f‖ = 1) ∨ ∃ i, (f : Ω) = C.x i ∧ ‖z ^ e * A.coeff e f / C.x i‖ = 1)

end
end Desingularization.LogResolution.FormalFlows
