import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ArcBoundaryCondition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

def pointSection (t : Fin n → K) (hj : j + 1 ≤ n) : K := t (Fin.castLE hj (Fin.last j))

structure FlowDatum (Y : ChartDatum p η t (j + 1) hj .flat) where
  lam : Y.T.K'
  lam_mem : (lam : P) ∈ Y.T.P₀ ∧ lam ≠ 0
  ψ : Y.T.K' →+* PowerSeries Y.T.K'
  const : ∀ x, PowerSeries.coeff 0 (ψ x) = x
  le : ∀ x m, ‖PowerSeries.coeff m (ψ x)‖ ≤ ‖x‖
  point_invariant : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → ψ x = PowerSeries.C x
  base_invariant : ∀ (x : Y.T.K') (h : K), h ∈ chartBasis k t j → (x : P) = η h → ψ x = PowerSeries.C x
  mv : ∀ x : Y.T.K', (x : P) = η (pointSection t hj) → ψ x = PowerSeries.C x + PowerSeries.C lam * PowerSeries.X
  iter : ∀ x l m, PowerSeries.coeff l (ψ (PowerSeries.coeff m (ψ x))) =
    ((l + m).choose l : Y.T.K') * PowerSeries.coeff (l + m) (ψ x)
  max : ¬ ∃ r ρ : ℝ, 1 < r ∧ ρ < 1 ∧ ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (Y.T.u i))‖ * r ^ m ≤ ρ
  φ : Fin (j + 1) → MvPowerSeries (Option (Fin (j + 1))) P
  flow : IsFlow Y.β' (Fin.last j) (lam : P) φ
  φ_eq : ∀ i (m : ℕ) (I : Fin (j + 1) →₀ ℕ), 0 < m →
    coeff (Finsupp.single none m + Finsupp.mapDomain some I) (φ i) =
      coeff I (Y.tay' (PowerSeries.coeff m (ψ (Y.T.u i))))

def FlowDatum.IsVisible {Y : ChartDatum p η t (j + 1) hj .flat} (W : FlowDatum Y) : Prop :=
  ∃ i m, 0 < m ∧ ‖PowerSeries.coeff m (W.ψ (Y.T.u i))‖ = 1

noncomputable def displacement {Q : Type u} [NormedField Q] [Algebra k Q] {σ : Type} (Ψ : K →ₐ[k] MvPowerSeries σ Q)
    (s : K) (lam : Q) : MvPowerSeries σ Q := lam⁻¹ • (Ψ s - C (constantCoeff (Ψ s)))

structure SeriesFieldData {Q : Type u} [NormedField Q] (N₀ N : Subfield Q) where
  ζ : {f : PowerSeries N₀ // IsBounded f} → Q
  mem : ∀ f, ζ f ∈ N
  add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  iso : ∀ f, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f.1
  cst : ∀ (c : N₀) f, f.1 = PowerSeries.C c → ζ f = c
  dense : ∀ x ∈ N, ∀ e : ℝ, 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e
  closed : IsClosed (N : Set Q)

structure InitialData {Y : ChartDatum p η t (j + 1) hj .flat} (W : FlowDatum Y) where
  E : FieldExtensionData k P
  N₀ : Subfield E.Q
  N₀_eq : N₀ = Y.T.KK.map (E.i : P →+* E.Q)
  N : Subfield E.Q
  Z : SeriesFieldData N₀ N
  small : AffineSemistableModels.IsSmall (N : Set E.Q)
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
  opb_s : IsOrthogonalBasis p us
  ue : Fin (j + 1) ⊕ Fin 1 → Kb
  ue_eq : (∀ i, (ue (.inl i) : E.Q) = E.i (Y.T.u i)) ∧ ∀ a, (ue (.inr a) : E.Q) = b₀
  opb_e : IsOrthogonalBasis p ue
  ε : Fin n ⊕ Fin 1 → N
  ε_eq : (∀ m, (ε (.inl m) : E.Q) = E.i (Y.T.ε (.inl m))) ∧ ∀ a, ε (.inr a) = b₀
  opbN : IsOrthogonalBasis p ε
  taylorExpansion : N →+* MvPowerSeries (Fin n ⊕ Fin 1) E.Q
  taylorExpansion_coeff : ∀ x, constantCoeff (taylorExpansion x) = x
  taylorExpansion_approx : ∀ m, taylorExpansion (ε m) = C (ε m : E.Q) + X m
  taylorExpansion_le : ∀ x I, ‖coeff I (taylorExpansion x)‖ ≤ ‖x‖
  taylorExpansion_mem : ∀ x I, coeff I (taylorExpansion x) ∈ N
  tay₀ : ∀ (x : Y.T.KK) (x' : N), (x' : E.Q) = E.i x → taylorExpansion x' =
    subst (Sum.elim (fun m => (X (.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) E.Q)) Fin.elim0)
      (map (E.i : P →+* E.Q) (Y.T.taylorExpansion x))
end

variable (k : Type u) [Field k] (p : ℕ)

def SatisfiedByAllFlatCharts (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j + 1 ≤ n},
    Valuation K ℝ≥0 → ChartDatum p η t (j + 1) hj .flat → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n),
    (∀ g, ‖η g‖ = v g) → Frame k p v t s → s ≤ j → ∀ Y : ChartDatum p η t (j + 1) hj .flat, X v Y

def HomsAgreeOnBase : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j), LargeAction k P → IsSeparatingBasis k t →
    (∀ m, IsBounded (beta S hj m)) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)) ∧ AllHomsAgree k (beta S hj) ∅

def HomExtension {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (β : Fin j → series j P) : Prop :=
  ∀ (E : FieldExtensionData k P) (a : Fin j → E.Q), IsInDomain a → ∃ (g : E.Q ≃ₐ[k] E.Q) (τ : Fin j → series j E.Q), MemValueGroup g ∧
    IsAutomorphism τ ∧ (∀ m, constantCoeff (τ m) = a m) ∧ (∀ m I, ‖coeff I (τ m - X m)‖ < 1) ∧
    ∀ m, comparison τ (map (E.i : P →+* E.Q) (β m)) = map (g : E.Q →+* E.Q) (map (E.i : P →+* E.Q) (β m))

def InjectiveOfFlat : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j) (w β' : Fin j → series j P), LargeAction k P → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)) →
    IsTowerLevel S hj .flat w β' → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β') ∧ ∀ (E : FieldExtensionData k P) (a a' : Fin j → E.Q), IsInDomain a → IsInDomain a' →
      (∀ m, evalAt a (map (E.i : P →+* E.Q) (β' m)) = evalAt a' (map (E.i : P →+* E.Q) (β' m))) → a = a'

def ExistsFlow : Prop := SatisfiedByAllFlatCharts k p fun _ Y => Nonempty (FlowDatum Y)

def CenterIsLine : Prop := SatisfiedByAllFlatCharts k p fun {K _ _ _ _ _ _ η _ t j hj} _ Y => ∀ (W : FlowDatum Y) (E : FieldExtensionData k _) (σ : Type)
  [Fintype σ] (Ψ : Y.S.M →ₐ[k] MvPowerSeries σ E.Q) (s : Y.S.M), (s : K) = pointSection t hj →
    IsContraction ((chartBasis k t j).comap Y.S.M.val) ((E.i.comp η).comp Y.S.M.val) Ψ → IntegralityCondition (displacement Ψ s (E.i W.lam))

def ExistsSeriesField : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (N₀ : Subfield P), LargeAction k P →
    IsClosed (N₀ : Set P) → ∃ (E : FieldExtensionData k P) (N : Subfield E.Q),
      Nonempty (SeriesFieldData (N₀.map (E.i : P →+* E.Q)) N) ∧ AffineSemistableModels.IsSmall (N : Set E.Q)

def ExistsInitialData : Prop := SatisfiedByAllFlatCharts k p fun _ Y => ∀ W : FlowDatum Y, Nonempty (InitialData W)

def AbstractHypotheses : Prop :=
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (Ks N : Subfield Q) (Lr : Subring Q) (i r : ℕ)
    (R : N →+* series (i + 1) Q) (τ : Fin (i + 1) → series i Q) (b₀ : N) (x : Fin r → N) (y : Fin i → series i Q),
    Ks ≤ N → Lr ≤ N.toSubring → (∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ Ks, ‖c‖ = ρ) →
    (∀ a I, ‖coeff I (R a)‖ ≤ ‖a‖) → (∀ a, constantCoeff (R a) = a) →
    (∀ a : N, (a : Q) ∈ Ks → R a = C (a : Q)) → (∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ l) ∧ constantCoeff (τ l) = 0) →
    ‖b₀‖ ≤ 1 → (∃ I, I ≠ 0 ∧ ‖coeff I (R b₀)‖ = 1) → (subst τ (R b₀) : series i Q) = C (b₀ : Q) →
    (b₀ : Q) ∈ Ks ⊔ Subfield.closure (Lr : Set Q) →
    (∀ a, ‖x a‖ ≤ 1 ∧ ∃ x' : Q, ‖x' - x a‖ < 1 ∧
      IsAlgebraic (Ks ⊔ Subfield.closure (Lr : Set Q) : Subfield Q) x') →
    (∀ l, ∃ G : MvPolynomial (Fin r) Q, (∀ I, ‖G.coeff I‖ ≤ 1) ∧
      ∀ I, ‖coeff I (y l - MvPolynomial.aeval (fun a => (subst τ (R (x a)) : series i Q)) G)‖ < 1) →
    (∀ (G : MvPolynomial (Fin i) Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖) →
    ∃ z : Fin (i + 1) → N, (∀ l, (z l : Q) ∈ Subring.closure ((Ks : Set Q) ∪ Lr) ∧ ‖z l‖ ≤ 1) ∧
      ∀ (G : MvPolynomial (Fin (i + 1)) Q) I, ∃ I',
        ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval (fun l => R (z l)) G)‖

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
