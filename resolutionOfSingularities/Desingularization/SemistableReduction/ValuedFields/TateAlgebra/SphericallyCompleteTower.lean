import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.StandardPropertyDatum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

structure FieldTower (S : ChartPredatum p ι t j) (hj : j ≤ n) (w : Fin j → series j P) (E : FieldExtensionData k P) where
  η : K →ₐ[k] E.Q
  K' : Subfield E.Q
  KK : Subfield E.Q
  le₁ : ∀ c, E.i c ∈ K'
  le₂ : K' ≤ KK
  sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K'
  small : IsSmall (KK : Set E.Q)
  u : Fin j → K'
  opb : IsOrthogonalBasis p u
  O : Subalgebra P (series n P)
  O_eq : ∀ f, f ∈ O ↔ IsBounded f
  ξ : O →+* E.Q
  ξ_iso : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P)
  ξ_C : ∀ c, ξ (algebraMap P O c) = E.i c
  ξ_L : ∀ (h : S.M) (f : O), (f : series n P) = S.Φ h → ξ f = η h
  K'_O : ∀ (f : O) (g : series j P), IsBounded g → (f : series n P) = chartLift hj (subst w g) → ξ f ∈ K'
  K'_imm : ∀ x ∈ K', x ≠ 0 → ∃ (a b : O) (g g' : series j P), IsBounded g ∧ IsBounded g' ∧
    (a : series n P) = chartLift hj (subst w g) ∧ (b : series n P) = chartLift hj (subst w g') ∧ ‖x - ξ a / ξ b‖ < ‖x‖
  u_eq : ∀ i (f : O), (f : series n P) = chartLift hj (w i) → (u i : E.Q) = ξ f
  Kj : Subfield E.Q
  KKj : Subfield E.Q
  Kj_eq : Kj = K' ⊔ Subfield.closure {x | ∃ (f : O) (g : series j P), (f : series n P) = chartLift hj g ∧ x = ξ f}
  Kj_sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Kj
  uj : Fin j → Kj
  uj_eq : ∀ i (f : O), (f : series n P) = X (Fin.castLE hj i) → (uj i : E.Q) = ξ f
  opbj : IsOrthogonalBasis p uj
  KKj_closed : IsClosed (KKj : Set E.Q)
  Kj_le : Kj ≤ KKj
  O_le : ∀ f, ξ f ∈ KKj
  KK_eq : KK = KKj ⊔ η.fieldRange.toSubfield
  εj : Fin n → KKj
  εj_eq : ∀ i (f : O), (f : series n P) = X i → (εj i : E.Q) = ξ f
  opbKj : IsOrthogonalBasis p εj
  ζ : {f : MvPowerSeries (valuationVector n j) Kj // IsBounded f} → KKj
  ζ_add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  ζ_mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  ζ_iso : ∀ f, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f.1
  ζ_C : ∀ (c : Kj) f, f.1 = C c → (ζ f : E.Q) = c
  ζ_O : ∀ (g : O) f, (∀ I (a : O), (a : series n P) = chartLift hj (coordinateValuation hj g I) → ((coeff I f.1 : Kj) : E.Q) = ξ a) →
    (ζ f : E.Q) = ξ g
  ζ_dense : ∀ (x : KKj) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e
  rad : ∃ (d e : ℕ) (b : Fin d → E.Q), (∀ i, b i ∈ Kj ∧ ‖b i‖ ≤ 1 ∧ ∃ c ∈ K', ‖b i ^ p ^ e - c‖ < 1) ∧
    (∀ x ∈ Kj, ∃ c : Fin d → E.Q, (∀ i, c i ∈ K') ∧ x = ∑ i, c i * b i) ∧
    ∀ c : Fin d → E.Q, (∀ i, c i ∈ K') → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖

structure TowerLayer {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P} {E : FieldExtensionData k P} (L : FieldTower S₀ hj w₀ E) where
  iso : ∀ h, ‖L.η h‖ = ‖ι h‖
  closed : IsClosed (L.KK : Set E.Q)
  L_le : ∀ h, L.η h ∈ L.KK
  ε : Fin n ⊕ Fin 0 → L.KK
  opbK : IsOrthogonalBasis p ε
  expansion : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  expansion_coeff : ∀ x, constantCoeff (expansion x) = x
  expansion_sub_lt : ∀ m, expansion (ε m) = C (ε m : E.Q) + X m
  expansion_le : ∀ x I, ‖coeff I (expansion x)‖ ≤ ‖x‖
  Φ : K →ₐ[k] series n E.Q
  vc : IsValuationCompatible p L.η Φ
  expansion_mem_field : ∀ h, expansion ⟨L.η h, L_le h⟩ = subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Φ h)
  st' : Fin j → MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  st_eq : ∀ i, st' i = expansion ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)
  S : ChartPredatum p L.η t j
  M_eq : S.M = S₀.M
  Φ_eq : ∀ (h : S₀.M) (h' : S.M) I (f : L.O), (h' : K) = h → (f : series n P) = hasseDeriv I (S₀.Φ h) →
    coeff I (S.Φ h') = L.ξ f
  tayj : L.KKj →+* series n E.Q
  tayj_c : ∀ x, constantCoeff (tayj x) = x
  tayj_ε : ∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m
  tayj_le : ∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖
  c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  c_int : ∀ m, IntegralityCondition (c m) ∧ constantCoeff (c m) = 0
  coeff_eq_expansion : ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), expansion ⟨x, hx⟩ = subst c (tayj x)
  w : Fin j → series j E.Q
  β' : Fin j → series j E.Q
  fac : ∀ m, IsBounded (β' m) ∧ beta S hj m = subst w (β' m)
  w_eq : ∀ i, st' i = subst c (chartLift hj (w i))
  tay' : L.K' →+* series j E.Q
  tay'_c : ∀ x, constantCoeff (tay' x) = x
  tay'_u : ∀ m, tay' (L.u m) = C (L.u m : E.Q) + X m
  tay'_le : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖
  tay'_eq : ∀ x : L.K', expansion ⟨x, L.le₂ x.2⟩ = subst st' (tay' x)
  c_rad : ∃ c' : Fin n → series n E.Q, UniversalSplitting.IsRadical p c' ∧
    ∀ m, c m = subst (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (c' m)
  tow : ∀ r, HullDynamics.IsTower p r w₀ → HullDynamics.IsTower p r w
end

variable (k : Type u) [Field k] (p : ℕ)

def AmalgamationPullback : Prop :=
  ∀ (E' E N : Type u) [NormedField E'] [NormedField E] [NormedField N] [IsUltrametricDist E]
    [IsUltrametricDist N] [CharP E' p] (σ : E' →+* E) (f : E' →+* N) (d j : ℕ) (b : Fin d → E) (u : Fin j → E),
    HullDynamics.iso σ → HullDynamics.iso f → Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete N → (∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖) →
    (∀ i, ‖b i‖ ≤ 1) → (∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i) →
    (∀ (c : Fin d → E') i, ‖c i‖ ≤ ‖∑ i', σ (c i') * b i'‖) → IsOrthogonalBasis p u →
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (f' : E →+* H) (σ' : N →+* H),
      HullDynamics.iso f' ∧ HullDynamics.iso σ' ∧ f'.comp σ = σ'.comp f ∧ Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete H ∧ IsOrthogonalBasis p (fun i => f' (u i)) ∧
      (∀ x, ∃ c : Fin d → N, x = ∑ i, σ' (c i) * f' (b i)) ∧
      ∀ (c : Fin d → N) i, ‖c i‖ ≤ ‖∑ i', σ' (c i') * f' (b i')‖

def seriesField : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (σ τ : Type) [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] (u : τ → N), IsOrthogonalBasis p u →
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (_ : CompleteSpace H)
      (O : Subring (MvPowerSeries σ N)) (ζ : O →+* H) (z : σ → O), (∀ f, f ∈ O ↔ IsBounded f) ∧
      (∀ f : O, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ N)) ∧ (∀ m, (z m : MvPowerSeries σ N) = X m) ∧
      (∀ (x : H) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e) ∧
      ∀ c : τ → O, (∀ i, (c i : MvPowerSeries σ N) = C (u i)) →
        IsOrthogonalBasis p (Sum.elim (fun i => ζ (c i)) fun m => ζ (z m))

def AllWeightedModels (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {ι : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} (_hj : j ≤ n) (_S : ChartPredatum p ι t j),
    ExtensionKind → (Fin j → series j P) → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (S : ChartPredatum p ι t j)
    (κ : ExtensionKind) (w β : Fin j → series j P), (∀ g, ‖ι g‖ = v g) → Frame k p v t s → s ≤ j → LargeAction k P → S.ideal →
    IsTowerLevel S hj κ w β → X hj S κ w

def ExistsCompatibleFields : Prop := AllWeightedModels k p fun {_ P _ _ _ _ _ _ _ _ _} hj S _ w => ∀ E₁ : FieldExtensionData k P,
  ∃ (E : FieldExtensionData k P) (e : E₁.Q →ₐ[k] E.Q), HullDynamics.iso e ∧ (∀ c, e (E₁.i c) = E.i c) ∧ Nonempty (FieldTower S hj w E)
def ExistsTowerLayer : Prop := AllWeightedModels k p fun hj S _ w => ∀ E (L : FieldTower S hj w E), Nonempty (TowerLayer L)
def TowerLayerConjecture : Prop := AllWeightedModels k p fun {K _ _ _ _ _ _ ι _ _ _} hj S _ w => ∀ E (L : FieldTower S hj w E) (_ : TowerLayer L),
  ∃ g : E.Q ≃ₐ[k] E.Q, HullDynamics.iso g ∧ ∀ h : K, g (E.i (ι h)) = L.η h
def StandardFormConjecture : Prop :=
  ∀ (K Q : Type u) [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (η η' : K →ₐ[k] Q)
    (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (S : ChartPredatum p η t j) (S' : ChartPredatum p η' t j) (g : Q ≃ₐ[k] Q),
    LargeAction k Q → Algebra.EssFiniteType k K → IsSeparatingBasis k t → S'.M = S.M → HullDynamics.iso g → (∀ h, g (η h) = η' h) →
    ∃ (τ : Fin n → series n Q) (σ : Fin j → series j Q), HullDynamics.autIdentityComponent τ ∧ HullDynamics.autIdentityComponent σ ∧
      (∀ m, τ (Fin.castLE hj m) = chartLift hj (σ m)) ∧
      (∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (map (g : Q →+* Q) (S.Φ h))) ∧
      (S.ideal → S'.ideal) ∧
      ∀ κ a a', IsInDomain a → IsInDomain a' → (IsRelated S' hj κ a a' ↔
        IsRelated S hj κ (fun m => g.symm (evalAt a (σ m))) fun m => g.symm (evalAt a' (σ m)))
def StandardBaseChange : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (S : ChartPredatum p η t j)
  (E : FieldExtensionData k P), LargeAction k P → ∃ S' : ChartPredatum p (E.i.comp η) t j, IsBaseChange S E S' ∧ (S.ideal → S'.ideal)
def towerLayerAt : Prop := AllWeightedModels k p fun hj S κ w => (κ = .inv → DeckTransformationProperties S hj) →
  ∀ E (L : FieldTower S hj w E) (Y : TowerLayer L), Y.S.ideal ∧ IsTowerLevel Y.S hj κ Y.w Y.β'
def towerInvariant : Prop :=
  ∀ (j : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (r : ℕ) (w : Fin j → series j Q),
    LargeAction k Q → HullDynamics.IsTower p r w → ∀ f : series j Q, IsBounded f →
    (∀ a a', IsInDomain a → IsInDomain a' → (∀ m, evalAt a (w m) = evalAt a' (w m)) → evalAt a f = evalAt a' f) →
    ∃ g : series j Q, IsBounded g ∧ f = subst w g
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
