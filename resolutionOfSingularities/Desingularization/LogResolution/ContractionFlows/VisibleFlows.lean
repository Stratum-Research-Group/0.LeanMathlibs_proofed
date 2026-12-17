import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.LogResolution.ContractionFlows.OverconvergentFlowOfUnitArc
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

def lastCoord (t : Fin n → K) (hj : j + 1 ≤ n) : K := t (Fin.castLE hj (Fin.last j))

structure LineFlow (Y : DescentLevel p η t (j + 1) hj .flat) where
  lam : Y.T.K'
  lam_mem : (lam : P) ∈ Y.T.P₀ ∧ lam ≠ 0
  ψ : Y.T.K' →+* PowerSeries Y.T.K'
  const : ∀ x, PowerSeries.coeff 0 (ψ x) = x
  le : ∀ x m, ‖PowerSeries.coeff m (ψ x)‖ ≤ ‖x‖
  apply_eq_C_of_mem_perfectSubfield : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → ψ x = PowerSeries.C x
  apply_eq_C_of_base : ∀ (x : Y.T.K') (h : K), h ∈ baseSubfield k t j → (x : P) = η h → ψ x = PowerSeries.C x
  mv : ∀ x : Y.T.K', (x : P) = η (lastCoord t hj) → ψ x = PowerSeries.C x + PowerSeries.C lam * PowerSeries.X
  iter : ∀ x l m, PowerSeries.coeff l (ψ (PowerSeries.coeff m (ψ x))) =
    ((l + m).choose l : Y.T.K') * PowerSeries.coeff (l + m) (ψ x)
  max : ¬ ∃ r ρ : ℝ, 1 < r ∧ ρ < 1 ∧ ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (Y.T.u i))‖ * r ^ m ≤ ρ
  φ : Fin (j + 1) → MvPowerSeries (Option (Fin (j + 1))) P
  flow : IsFlow Y.β' (Fin.last j) (lam : P) φ
  φ_eq : ∀ i (m : ℕ) (I : Fin (j + 1) →₀ ℕ), 0 < m →
    coeff (Finsupp.single none m + Finsupp.mapDomain some I) (φ i) =
      coeff I (Y.tay' (PowerSeries.coeff m (ψ (Y.T.u i))))

def LineFlow.IsVisible {Y : DescentLevel p η t (j + 1) hj .flat} (W : LineFlow Y) : Prop :=
  ∃ i m, 0 < m ∧ ‖PowerSeries.coeff m (W.ψ (Y.T.u i))‖ = 1

noncomputable def normalizedDisplacement {Q : Type u} [NormedField Q] [Algebra k Q] {σ : Type} (Ψ : K →ₐ[k] MvPowerSeries σ Q)
    (s : K) (lam : Q) : MvPowerSeries σ Q := lam⁻¹ • (Ψ s - C (constantCoeff (Ψ s)))

structure BoundedSeriesField {Q : Type u} [NormedField Q] (N₀ N : Subfield Q) where
  ζ : {f : PowerSeries N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → Q
  mem : ∀ f, ζ f ∈ N
  add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  iso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1
  cst : ∀ (c : N₀) f, f.1 = PowerSeries.C c → ζ f = c
  dense : ∀ x ∈ N, ∀ e : ℝ, 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e
  closed : IsClosed (N : Set Q)

structure FlowStartData {Y : DescentLevel p η t (j + 1) hj .flat} (W : LineFlow Y) where
  E : BigIsometricExtension k P
  N₀ : Subfield E.Q
  N₀_eq : N₀ = Y.T.KK.map (E.i : P →+* E.Q)
  N : Subfield E.Q
  Z : BoundedSeriesField N₀ N
  small : DeckTransformations.CardLtResidueField (N : Set E.Q)
  b₀ : N
  b₀_eq : ∀ f, f.1 = PowerSeries.X → Z.ζ f = b₀
  κ : Y.T.K' →+* E.Q
  κ_eq : ∀ (x : Y.T.K') f, (∀ m, ((PowerSeries.coeff m f.1 : N₀) : E.Q) =
    (-1) ^ m * E.i (PowerSeries.coeff m (W.ψ x) : Y.T.K')) → κ x = Z.ζ f
  κ_iso : ∀ x, ‖κ x‖ = ‖x‖
  Kb : Subfield E.Q
  Kb_le : Kb ≤ N
  Kb_closed : IsClosed (Kb : Set E.Q)
  Kb_mem : ∀ f, (∀ m, ∃ x : Y.T.K', ((PowerSeries.coeff m f.1 : N₀) : E.Q) = E.i x) → Z.ζ f ∈ Kb
  Kb_dense : ∀ x ∈ Kb, ∀ e : ℝ, 0 < e → ∃ f g, (∀ m, (∃ y : Y.T.K', ((PowerSeries.coeff m f.1 : N₀) : E.Q) = E.i y) ∧
    ∃ y : Y.T.K', ((PowerSeries.coeff m g.1 : N₀) : E.Q) = E.i y) ∧ ‖x - Z.ζ f / Z.ζ g‖ < e
  us : Fin (j + 1) ⊕ Fin 1 → Kb
  us_eq : (∀ i, (us (.inl i) : E.Q) = κ (Y.T.u i)) ∧ ∀ a, (us (.inr a) : E.Q) = b₀
  opb_s : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p us
  ue : Fin (j + 1) ⊕ Fin 1 → Kb
  ue_eq : (∀ i, (ue (.inl i) : E.Q) = E.i (Y.T.u i)) ∧ ∀ a, (ue (.inr a) : E.Q) = b₀
  opb_e : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ue
  ε : Fin n ⊕ Fin 1 → N
  ε_eq : (∀ m, (ε (.inl m) : E.Q) = E.i (Y.T.ε (.inl m))) ∧ ∀ a, ε (.inr a) = b₀
  opbN : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε
  taylor : N →+* MvPowerSeries (Fin n ⊕ Fin 1) E.Q
  constantCoeff_taylor : ∀ x, constantCoeff (taylor x) = x
  taylor_ambientCoords : ∀ m, taylor (ε m) = C (ε m : E.Q) + X m
  norm_coeff_taylor_le : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
  coeff_taylor_mem : ∀ x I, coeff I (taylor x) ∈ N
  tay₀ : ∀ (x : Y.T.KK) (x' : N), (x' : E.Q) = E.i x → taylor x' =
    subst (Sum.elim (fun m => (X (.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) E.Q)) Fin.elim0)
      (map (E.i : P →+* E.Q) (Y.T.taylor x))
end

variable (k : Type u) [Field k] (p : ℕ)

def ForallFlatLevel (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j + 1 ≤ n},
    Valuation K ℝ≥0 → DescentLevel p η t (j + 1) hj .flat → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j + 1 ≤ n),
    (∀ g, ‖η g‖ = v g) → ValuedPBasisFrame k p v G t s e' → s ≤ j → ∀ Y : DescentLevel p η t (j + 1) hj .flat, Y.sF = s → Y.eF = e' →
      Y.T.an.kap = G.kap → X v Y

def BaseMapHomogeneous : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingBasis k t →
    (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k (baseMap S hj) ∅

def IsStronglyHomogeneous {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∀ (E : BigIsometricExtension k P) (a : Fin j → E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∃ (g : E.Q ≃ₐ[k] E.Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q), Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ m, constantCoeff (τ m) = a m) ∧ (∀ m I, ‖coeff I (τ m - X m)‖ < 1) ∧
    ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map (E.i : P →+* E.Q) (β m)) = map (g : E.Q →+* E.Q) (map (E.i : P →+* E.Q) (β m))

def FlatLevelEtaleInjective : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j) (w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)) →
    IsQuotientCoordinates S hj .flat w β' → Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') ∧ ∀ (E : BigIsometricExtension k P) (a a' : Fin j → E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (β' m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E.i : P →+* E.Q) (β' m))) → a = a'

def ExistsFlow : Prop := ForallFlatLevel k p fun _ Y => Nonempty (LineFlow Y)

def ContractionDisplacementIntegral : Prop := ForallFlatLevel k p fun {K _ _ _ _ _ _ η _ t j hj} _ Y => ∀ (W : LineFlow Y) (E : BigIsometricExtension k _) (σ : Type)
  [Fintype σ] (Ψ : Y.S.M →ₐ[k] MvPowerSeries σ E.Q) (s : Y.S.M), (s : K) = lastCoord t hj →
    IsContractingPolydisc ((baseSubfield k t j).comap Y.S.M.val) ((E.i.comp η).comp Y.S.M.val) Ψ → CoeffNormLeOne (normalizedDisplacement Ψ s (E.i W.lam))

def ExistsBoundedSeriesField : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (N₀ : Subfield P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    IsClosed (N₀ : Set P) → ∃ (E : BigIsometricExtension k P) (N : Subfield E.Q),
      Nonempty (BoundedSeriesField (N₀.map (E.i : P →+* E.Q)) N) ∧ DeckTransformations.CardLtResidueField (N : Set E.Q)

def ExistsTaylorChart : Prop := ForallFlatLevel k p fun _ Y => ∀ W : LineFlow Y, Nonempty (FlowStartData W)

def ExistsNormDetectingResidueCoords : Prop :=
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (Ks N : Subfield Q) (Lr : Subring Q) (i r : ℕ)
    (R : N →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (i + 1) Q) (τ : Fin (i + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries i Q) (b₀ : N) (x : Fin r → N) (y : Fin i → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries i Q),
    Ks ≤ N → Lr ≤ N.toSubring → (∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ Ks, ‖c‖ = ρ) →
    (∀ a I, ‖coeff I (R a)‖ ≤ ‖a‖) → (∀ a, constantCoeff (R a) = a) →
    (∀ a : N, (a : Q) ∈ Ks → R a = C (a : Q)) → (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ l) ∧ constantCoeff (τ l) = 0) →
    ‖b₀‖ ≤ 1 → (∃ I, I ≠ 0 ∧ ‖coeff I (R b₀)‖ = 1) → (subst τ (R b₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries i Q) = C (b₀ : Q) →
    (b₀ : Q) ∈ Ks ⊔ Subfield.closure (Lr : Set Q) →
    (∀ a, ‖x a‖ ≤ 1 ∧ ∃ x' : Q, ‖x' - x a‖ < 1 ∧
      IsAlgebraic (Ks ⊔ Subfield.closure (Lr : Set Q) : Subfield Q) x') →
    (∀ l, ∃ G : MvPolynomial (Fin r) Q, (∀ I, ‖G.coeff I‖ ≤ 1) ∧
      ∀ I, ‖coeff I (y l - MvPolynomial.aeval (fun a => (subst τ (R (x a)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries i Q)) G)‖ < 1) →
    (∀ (G : MvPolynomial (Fin i) Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖) →
    ∃ z : Fin (i + 1) → N, (∀ l, (z l : Q) ∈ Subring.closure ((Ks : Set Q) ∪ Lr) ∧ ‖z l‖ ≤ 1) ∧
      ∀ (G : MvPolynomial (Fin (i + 1)) Q) I, ∃ I',
        ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval (fun l => R (z l)) G)‖

end Desingularization.LogResolution.ArtinSchreierFlows
