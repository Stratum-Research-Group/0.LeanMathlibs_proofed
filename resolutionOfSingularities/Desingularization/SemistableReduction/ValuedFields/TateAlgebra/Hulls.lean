import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

structure TowerLayer.SurjectiveLayer (Y : TowerLayer L) : Prop where
  st_iso : ∀ g : series j E.Q, IsBounded g → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst Y.st' g : MvPowerSeries (Fin n ⊕ Fin 0) E.Q) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g
  st_surj : ∀ (E' : FieldExtensionData k E.Q) (z : Fin j → E'.Q), IsInDomain z → ∃ a : Fin n ⊕ Fin 0 → E'.Q, (∀ m, ‖a m‖ < 1) ∧
    ∀ i, evalAt a (map (E'.i : E.Q →+* E'.Q) (Y.st' i)) = z i

structure TowerLayer.Action (Y : TowerLayer L) : Prop where
  act : ∀ (E' : FieldExtensionData k E.Q) (g : E'.Q ≃ₐ[k] E'.Q), IsIsoOver (Set.range fun h => E'.i (L.η h)) g →
    ∃ (τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q) (σ : Fin j → series j E'.Q),
      (∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧
      IsAutomorphism σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (map ((g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q)) (Y.expansion ⟨L.η h, Y.L_le h⟩)) =
        map (E'.i : E.Q →+* E'.Q) (Y.expansion ⟨L.η h, Y.L_le h⟩)) ∧
      ∀ i, subst τ (map ((g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q)) (Y.st' i)) =
        subst (fun i' => map (E'.i : E.Q →+* E'.Q) (Y.st' i')) (σ i)

structure TowerLayer.Graded (Y : TowerLayer L) : Prop where
  grB : ∀ (h : K) (N : ℕ), h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K), (∀ s, b s ∈ chartBasis k t j) ∧
    (∀ s, ‖L.η (b s * a s ^ p ^ N)‖ ≤ ‖L.η h‖) ∧ ‖L.η (h - ∑ s, b s * a s ^ p ^ N)‖ < ‖L.η h‖
  prim : ∀ x ∈ L.K' ⊔ L.η.fieldRange.toSubfield, ∀ g : Polynomial E.Q, (∀ i, g.coeff i ∈ L.K' ∧ ‖g.coeff i‖ ≤ 1) →
    ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 → ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ L.K', ‖x - c‖ < 1

structure TowerLayer.IdealHull (Y : TowerLayer L) where
  Hj : NormalHull L.η Y.S.M (chartBasis k t j) (n - j)
  Hj_over : ∃ e : Fin (n - j) ≃ valuationVector n j, ∃ Ψ : Y.S.M →ₐ[k] series (n - j) E.Q, LiesOver Hj Ψ ∧
    ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ h))
  hull_isCartesian : ∀ (r : ℕ) (h : Fin r → Y.S.M) (A : Matrix (Fin r) (Fin r) L.Kj),
    (∀ (y : Fin r → L.Kj) a, ‖y a‖ ≤ ‖∑ b, (y b : E.Q) * ∑ l, (A b l : E.Q) * L.η (h l)‖) →
    ∀ (y : Fin r → E.Q) a, ‖y a‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ b, y b • ∑ l, (A b l : E.Q) • Hj.ex (h l))

structure TowerLayer.BaseHull (Y : TowerLayer L) where
  H : NormalHull L.η ⊤ (chartBasis k t j) (n - j)
  lift : Fin n ⊕ Fin 0 → series (n - j) E.Q
  lift_int : ∀ a, IntegralityCondition (lift a) ∧ constantCoeff (lift a) = 0
  lift_L : ∀ h : K, subst lift (Y.expansion ⟨L.η h, Y.L_le h⟩) = H.ex ⟨h, trivial⟩
  lift_st : ∀ i, subst lift (Y.st' i) = (0 : series (n - j) E.Q)
  ovr : ∃ Ψ, LiesOver H Ψ ∧ PolynomialChartData L.η ⊤ (chartBasis k t j) Ψ

def TowerLayer.BaseHull.Independent {Y : TowerLayer L} (Z : Y.BaseHull) : Prop :=
  ∃ y : Fin (n - j) → series (n - j) E.Q,
    (∀ l, y l ∈ Submodule.span L.K' (Set.range Z.H.ex) ∧ IntegralityCondition (y l)) ∧
    ∀ (G : MvPolynomial (Fin (n - j)) E.Q) I, ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval y G)

def TowerLayer.BaseHull.content {Y : TowerLayer L} (Z : Y.BaseHull) : Prop :=
  ∀ E' : FieldExtensionData k E.Q, ∃ S : Set (K →ₐ[k] E'.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E'.Q,
    IsNear (fun h => E'.i (L.η h)) Q → (∀ h ∈ chartBasis k t j, Q h = E'.i (L.η h)) → ∃ Q' ∈ S, ∃ g : E'.Q ≃ₐ[k] E'.Q,
      MemValueGroup g ∧ (∀ h, g (E'.i (L.η h)) = Q' h) ∧ ∃ z : Fin (n - j) → E'.Q, IsInDomain z ∧
        ∀ h : K, Q h = g (evalAt z (map (E'.i : E.Q →+* E'.Q) (Z.H.ex ⟨h, trivial⟩)))

end

variable (k : Type u) [Field k] (p : ℕ)

def surjectiveLayer : Prop := AllWeightedModels k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TowerLayer L), Y.SurjectiveLayer
def actionLayer : Prop := AllWeightedModels k p fun hj S κ w => ∀ E (L : FieldTower S hj w E) (Y : TowerLayer L),
  IsTowerLevel Y.S hj κ Y.w Y.β' → Y.Action
def translateHull : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ ι => ∀ (M B₀ : IntermediateField k K) (m : ℕ)
  (E₁ E : FieldExtensionData k P) (e : E₁.Q →ₐ[k] E.Q) (g : E.Q ≃ₐ[k] E.Q) (η : K →ₐ[k] E.Q) (Ψ : M →ₐ[k] series m P)
  (H : NormalHull (E₁.i.comp ι) M B₀ m) (Ψ₁ : M →ₐ[k] series m E₁.Q) (Ψ' : M →ₐ[k] series m E.Q),
  HullDynamics.iso e → (∀ c, e (E₁.i c) = E.i c) → HullDynamics.iso g → (∀ h, g (E.i (ι h)) = η h) → PolynomialChartData ι M B₀ Ψ →
  (∀ h, Ψ₁ h = map (E₁.i : P →+* E₁.Q) (Ψ h)) → LiesOver H Ψ₁ → PolynomialChartData η M B₀ Ψ' →
  ∃ H' : NormalHull η M B₀ m, LiesOver H' Ψ'
def HasHulls {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {ι : K →ₐ[k] P} {n : ℕ}
    {t : Fin n → K} {j : ℕ} (S : ChartPredatum p ι t j) (E : FieldExtensionData k P) : Prop :=
  ∀ (M : IntermediateField k K) (η : K →ₐ[k] E.Q) (g : E.Q ≃ₐ[k] E.Q) (Ψ' : M →ₐ[k] series (n - j) E.Q),
    (M = S.M ∨ M = ⊤) → HullDynamics.iso g → (∀ h, g (E.i (ι h)) = η h) → PolynomialChartData η M (chartBasis k t j) Ψ' →
    ∃ H' : NormalHull η M (chartBasis k t j) (n - j), LiesOver H' Ψ'
def ExistsHulls : Prop := AllWeightedModels k p fun {_ P _ _ _ _ _ _ _ _ _} _ S _ _ => ∃ E₁ : FieldExtensionData k P,
  ∀ (E : FieldExtensionData k P) (e : E₁.Q →ₐ[k] E.Q), HullDynamics.iso e → (∀ c, e (E₁.i c) = E.i c) → HasHulls k p S E
def ExistsIdealHull : Prop := AllWeightedModels k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TowerLayer L), HasHulls k p S E →
  Nonempty Y.IdealHull
def ExistsBaseHull : Prop := AllWeightedModels k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TowerLayer L), HasHulls k p S E →
  ∃ Z : Y.BaseHull, Z.content
def gradedLayer : Prop := AllWeightedModels k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TowerLayer L), Y.Graded
def layerInduction : Prop := AllWeightedModels k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TowerLayer L) (_ : Y.IdealHull) (Z : Y.BaseHull),
  Z.Independent

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
