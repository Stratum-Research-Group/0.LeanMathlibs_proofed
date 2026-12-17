import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorData
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure GroundDescentLevel [IsUltrametricDist P] (p : ℕ) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
    (κ : QuotientKind) {v : Valuation K ℝ≥0} (G : Ground p K v) (s e' : ℕ) where
  P₀ : Type u
  [instNormedFieldModelField : NormedField P₀]
  [um : IsUltrametricDist P₀]
  [instAlgebraModelField : Algebra k P₀]
  big₀ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P₀
  ι₀ : K →ₐ[k] P₀
  iso₀ : ∀ h, ‖ι₀ h‖ = ‖η h‖
  S₀ : TangentModelData p ι₀ t j
  J₀ : S₀.HasNormDetectingFibers
  w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀
  β₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀
  st₀ : IsQuotientCoordinates S₀ hj κ w₀ β₀
  i₀ : P₀ →ₐ[k] P
  T : HullSetting p η n 0 j (n - j) G
  cnt : T.CountableFiberComponents
  P₀_eq : ∀ x, x ∈ T.P₀ ↔ x ∈ Set.range i₀
  B₀_eq : T.B₀ = baseSubfield k t j
  O : Subalgebra P₀ (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀)
  O_eq : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f
  ξ : O →+* P
  ξ_iso : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀)
  ξ_C : ∀ c, ξ (algebraMap P₀ O c) = i₀ c
  ξ_L : ∀ (h : S₀.M) (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = S₀.Φ h → ξ f = η h
  K'_O : ∀ (f : O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (subst w₀ g) → ξ f ∈ T.K'
  K'_imm : ∀ x ∈ T.K', x ≠ 0 → ∃ (a b : O) (g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧
    (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (subst w₀ g) ∧ (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (subst w₀ g') ∧ ‖x - ξ a / ξ b‖ < ‖x‖
  u_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (w₀ i) → (T.u i : P) = ξ f
  Kj : Subfield P
  KKj : Subfield P
  Kj_eq : Kj = T.K' ⊔ Subfield.closure {x | ∃ (f : O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj g ∧ x = ξ f}
  Kj_sph : Desingularization.AbsorbingWords.SphericallyComplete Kj
  uj : Fin j → Kj
  uj_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = X (Fin.castLE hj i) → (uj i : P) = ξ f
  opbj : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p uj
  KKj_closed : IsClosed (KKj : Set P)
  Kj_le : Kj ≤ KKj
  O_le : ∀ f, ξ f ∈ KKj
  KK_eq : T.KK = KKj ⊔ η.fieldRange.toSubfield
  εj : Fin n → KKj
  εj_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = X i → (εj i : P) = ξ f
  opbKj : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p εj
  ζ : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → KKj
  ζ_add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  ζ_mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  ζ_iso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1
  ζ_C : ∀ (c : Kj) f, f.1 = C c → (ζ f : P) = c
  ζ_O : ∀ (g : O) f, (∀ I (a : O), (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (fiberCoeff hj g I) → ((coeff I f.1 : Kj) : P) = ξ a) →
    (ζ f : P) = ξ g
  ζ_dense : ∀ (x : KKj) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e
  S : TangentModelData p η t j
  M_eq : S.M = S₀.M
  Φ_eq : ∀ (h : S₀.M) (h' : S.M) I (f : O), (h' : K) = h → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = hasseDeriv I (S₀.Φ h) →
    coeff I (S.Φ h') = ξ f
  J : S.HasNormDetectingFibers
  tayj : KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P
  tayj_c : ∀ x, constantCoeff (tayj x) = x
  tayj_ε : ∀ m, tayj (εj m) = C (εj m : P) + X m
  tayj_le : ∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖
  c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) P
  c_int : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0
  taylor_anchorCoeff : ∀ (x : KKj) (hx : (x : P) ∈ T.KK), T.taylor ⟨x, hx⟩ = subst c (tayj x)
  w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  st : IsQuotientCoordinates S hj κ w β'
  w_eq : ∀ i, T.st i = subst c (baseToAll hj (w i))
  tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  tay'_c : ∀ x, constantCoeff (tay' x) = x
  tay'_u : ∀ m, tay' (T.u m) = C (T.u m : P) + X m
  tay'_le : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖
  tay'_eq : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x)
  Hj : PolydiscHull η S.M T.B₀ (n - j)
  Hj_over : ∃ e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ∃ Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P, IsHullOver Hj Ψ ∧
    ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h))
  levelHull_isCartesian : ∀ (r : ℕ) (h : Fin r → S.M) (A : Matrix (Fin r) (Fin r) Kj),
    (∀ (y : Fin r → Kj) a, ‖y a‖ ≤ ‖∑ b, (y b : P) * ∑ l, (A b l : P) * η (h l)‖) →
    ∀ (y : Fin r → P) a, ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : P) • Hj.ex (h l))
  small₀ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι₀)
  fiberNearConstantBase : FiberSeriesNearConstant S₀ s e'
  fiberNearConstant : FiberSeriesNearConstant S s e'
  tb_eq : ∀ i, T.tb (Fin.cast T.l_eqj.symm i) = t (Fin.castLE hj i)
  kst_le : ∀ c ∈ T.an.kst, c ∈ S₀.M
  sg0 : Fin T.an.e'' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀
  sg0_int : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sg0 b) ∧ CoeffNormLeOne (sg0 b)
  al0 : T.an.kst →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀
  al0_int : ∀ c, CoeffNormLeOne (al0 c)
  al0_ss : ∀ b, al0 (T.an.ss b) = sg0 b
  al0_lnk : ∀ c : T.an.kst, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨c, kst_le c c.2⟩ - baseToAll hj (subst w₀ (al0 c))) ≤ T.an.ρ0
  al_eq : ∀ (c : T.an.kst) (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (subst w₀ (al0 c)) → ((T.an.al c : T.K') : P) = ξ f
  ss_eq : ∀ b, ∃ m : Fin n, j ≤ (m : ℕ) ∧ (T.an.ss b : K) = t m ^ p ^ T.an.a
  e''_eq : T.an.e'' = s + e' - max j s
  ss_idx : ∀ b : Fin T.an.e'', ∃ m : Fin n, (m : ℕ) = max j s + b ∧ (T.an.ss b : K) = t m ^ p ^ T.an.a

attribute [instance] GroundDescentLevel.instNormedFieldModelField GroundDescentLevel.um GroundDescentLevel.instAlgebraModelField
end

section
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {v : Valuation K ℝ≥0}

def IsNormalized (G : Ground p K v) : Prop :=
  ∃ (a b c d M : ℕ) (sI : Fin a → G.kap) (W : Fin b → K) (x' : Fin c → K) (s' : Fin d → G.kap) (t'' : Fin M → K),
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim (fun i => (sI i : K)) (Sum.elim W (Sum.elim x' (Sum.elim (fun i => (s' i : K)) t'')))) ∧
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim sI s') ∧
    IsResiduePBasis p v (Sum.elim (fun i => (sI i : K)) W) ∧
    IsValueGroupModPBasis p v x' ∧
    Desingularization.AlgebraicIndependentResidues G.kap v W
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ForallIsometricPoint (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {v : Valuation K ℝ≥0}, Ground p K v → (K →ₐ[k] P) → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : Ground p K v) (η : K →ₐ[k] P), HasNontrivialValuation G → IsThick G → (∀ g, ‖η g‖ = v g) →
      Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) → X G η

def ForallDescentLevel (κ : QuotientKind) (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {v : Valuation K ℝ≥0} {G : Ground p K v} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
    {hj : j ≤ n} (s e' : ℕ), GroundDescentLevel p η t j hj κ G s e' → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : Ground p K v) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n),
    (∀ g, ‖η g‖ = v g) → GroundFrame p G t s e' → s ≤ j → ∀ Y : GroundDescentLevel p η t j hj κ G s e', X s e' Y

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
