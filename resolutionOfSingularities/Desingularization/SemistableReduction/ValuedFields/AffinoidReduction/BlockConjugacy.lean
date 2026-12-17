import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.StandardPropertyDatum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

structure IsBlockAdmissible (T : ReductionSetting p η n n' j) {r : ℕ} (b : Fin r → T.K') : Prop where
  sep : ∀ s, ∃ f : Polynomial K, f.Monic ∧ (∀ i, f.coeff i ∈ T.B₀) ∧ f.Separable ∧
    f.eval₂ (η : K →+* P) (b s) = 0
  rel : ∀ (r' : ℕ) (g : Fin r' → K) (c : Fin r' → P), (∀ s, c s ∈ T.K') → ∑ s, c s * η (g s) = 0 →
    ∃ (e : ℕ) (a : Fin e → P) (d : Fin e → Fin r' → P), (∀ l, a l ∈ T.K') ∧
      (∀ l s, d l s ∈ Subfield.closure (η '' T.B₀ ∪ Set.range fun s => (b s : P))) ∧
      (∀ l, ∑ s, d l s * η (g s) = 0) ∧ ∀ s, c s = ∑ l, a l * d l s

def baseFieldExtensionData {R : Type u} [Zero R] (n : ℕ) {j : ℕ} (a : Fin j → R) : Fin n → R :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0
end

variable (k : Type u) [Field k] (p : ℕ)

def definingRelation : Prop := AllSemistableModels k p fun T => ∃ (r : ℕ) (b : Fin r → T.K'), IsBlockAdmissible T.toReductionSetting b

def chartTargetRing (κ : ExtensionKind) : Prop := ExistsChartDatumEverywhere k p κ fun {_ P _ _ _ _ _ η n t j hj} _ _ Y =>
  (∀ (f f' : Y.O) I, (f' : series n Y.P₀) = hasseDeriv I (f : series n Y.P₀) →
    coeff I (Y.tayj ⟨Y.ξ f, Y.O_le f⟩) = Y.ξ f') ∧
  (∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) ∧
  (∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x)) ∧
  (∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = C (x : P)) ∧
  (∀ (x : Y.T.K') I, coeff I (Y.tay' x) ∈ Y.T.K') ∧
  ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m

def chartPropertyDatum (κ : ExtensionKind) : Prop := ExistsChartDatumEverywhere k p κ fun {_ P _ _ _ _ _ _ _ _ j _} _ _ Y =>
  ∀ G : GlobalFrame p j P, ∃ β : Fin j → G.O, (∀ m, (β m : series j P) = Y.β' m) ∧ PropertyDatum k p G β

def IsBlockConjugate : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j), LargeAction k P → IsSeparatingBasis k t → ∀ (a : Fin n → P) (g : P ≃ₐ[k] P), IsInDomain a →
    (∀ x, ‖g x‖ = ‖x‖) → (∀ h : S.M, g (η h) = evalAt a (S.Φ h)) →
    ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
      blockBound S hj (fun m => a (Fin.castLE hj m)) (fun s => g (c s)) h = blockBound S hj 0 c h

def blockField (κ : ExtensionKind) : Prop := ExistsChartDatumEverywhere k p κ fun {_ P _ _ _ _ _ η _ t j hj} _ _ Y =>
  ∀ (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp η) t j), IsBaseChange Y.S E S' →
    (∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h' : Fin r → S'.M), (∀ s, (h' s).1 = (h s).1) →
      blockBound S' hj 0 c h' = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (Y.Hj.ex (h s)))) ∧
    (∀ (r : ℕ) (c : Fin r → P) (h' : Fin r → S'.M), (∀ s, c s ∈ Y.Kj) →
      blockBound S' hj 0 (fun s => E.i (c s)) h' = ‖∑ s, c s * η (h' s)‖) ∧
    ∀ γ : E.Q ≃ₐ[k] E.Q, IsIsoOver (E.i '' Y.Kj) γ → ∀ (r : ℕ) (c : Fin r → E.Q) (h' : Fin r → S'.M),
      blockBound S' hj 0 (fun s => γ (c s)) h' = blockBound S' hj 0 c h'

def BlockHull (κ : ExtensionKind) : Prop := ExistsChartDatumEverywhere k p κ fun {_ P _ _ _ _ _ η _ t j hj} _ _ Y =>
  ∀ (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp η) t j), IsBaseChange Y.S E S' →
    ∀ (r : ℕ) (c : Fin r → E.Q) (h' : Fin r → S'.M),
      blockBound S' hj 0 c h' = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (Y.T.H.ex ⟨(h' s).1, trivial⟩))

def nearbyField (κ : ExtensionKind) : Prop := ExistsChartDatumEverywhere k p κ fun {_ P _ _ _ _ _ _ n _ j _} _ _ Y =>
  ∀ (E : FieldExtensionData k P) (σ : E.Q ≃ₐ[k] E.Q), IsIsoOver (E.i '' Y.T.K') σ →
    ∃ (a : Fin j → E.Q) (g : E.Q ≃ₐ[k] E.Q), IsInDomain a ∧ MemValueGroup g ∧
      (∀ m, evalAt a (map (E.i : P →+* E.Q) (Y.w m)) = 0) ∧
      (∀ x : Y.KKj, g (E.i x) = evalAt (baseFieldExtensionData n a) (map (E.i : P →+* E.Q) (Y.tayj x))) ∧
      ∀ x ∈ Y.Kj, g (E.i x) = σ (E.i x)

def nuInvariant : Prop := ExistsChartDatumEverywhere k p .inv fun {_ P _ _ _ _ _ η _ t j hj} _ _ Y =>
  ∀ (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp η) t j), IsBaseChange Y.S E S' →
    ∀ σ : E.Q ≃ₐ[k] E.Q, IsIsoOver (E.i '' Y.T.K') σ → ∀ (r : ℕ) (c : Fin r → E.Q) (h' : Fin r → S'.M),
      blockBound S' hj 0 (fun s => σ (c s)) h' = blockBound S' hj 0 c h'

def separableSubfield : Prop := ExistsChartDatumEverywhere k p .inv fun {_ P _ _ _ _ _ η _ _ j _} _ _ Y =>
  ∀ (F : OrthogonalFrame Y.T.toReductionSetting) (r : ℕ) (b : Fin r → Y.T.K'), IsBlockAdmissible Y.T.toReductionSetting b →
  ∀ (E : FieldExtensionData k P) (e : Fin j → E.Q) (φ : Y.T.K' →+* E.Q), IsInDomain e →
    (∀ x, φ x = evalAt e (map (E.i : P →+* E.Q) (Y.tay' x))) →
    (∀ x : Y.T.K', (x : P) ∈ η '' Y.T.B₀ → φ x = E.i x) → (∀ s, φ (b s) = E.i (b s)) →
    DimensionThree.LiesWithin (F.A.map E.i) (Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩) 1 → e = 0

def fieldGenerator : Prop := AllSemistableModels k p fun {K P _ _ _ _ _ η _ _ _ _} T => ∀ (F : OrthogonalFrame T.toReductionSetting) (A : Subring P),
  (A : Set P) = T.toReductionSetting.ambientAlgebra → ∀ (E : FieldExtensionData k P) (Q : K →ₐ[k] E.Q),
    (∀ (r : ℕ) (g : Fin r → K) (G : MvPolynomial (Fin r) P), (∀ I, G.coeff I ∈ T.K') →
      MvPolynomial.eval (fun l => η (g l)) G = 0 →
      MvPolynomial.eval₂ (E.i : P →+* E.Q) (fun l => Q (g l)) G = 0) →
    (∀ a, ‖∑ l, E.i (F.A a l) * Q (F.h l)‖ ≤ 1) →
    ∃ χ : A →+* E.Q, (∀ y, ‖χ y‖ ≤ ‖(y : P)‖) ∧ (∀ y : A, (y : P) ∈ T.K' → χ y = E.i y) ∧
      ∀ (y : A) (h : K), (y : P) = η h → χ y = Q h

structure TateFinitenessData {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : LiftedReductionData p η n n' j m)
    (E : FieldExtensionData k P) where
  w : Fin m → T.KK
  w_mem : ∀ l, (w l : P) ∈ T.toReductionSetting.ambientAlgebra
  gauss : GaussLemma T.K' fun l => (w l : P)
  s : ℕ
  b : Fin s → P
  b_mem : ∀ i, b i ∈ T.toReductionSetting.ambientAlgebra ∧ ‖b i‖ ≤ 1
  span : ∀ y ∈ T.toReductionSetting.ambientAlgebra, ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' (fun l => (w l : P)) ‖y‖ (c i)) ∧
    y = ∑ i, c i * b i
  gaussE : ∀ (G : MvPolynomial (Fin m) E.Q) I, ‖G.coeff I‖ ≤
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval (fun l => map (E.i : P →+* E.Q) (T.restriction (w l))) G)
  s' : ℕ
  b' : Fin s' → series m E.Q
  b'_mem : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (b' i) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (b' i) ≤ 1
  spanE : ∀ f : series m E.Q, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f → ∃ c : Fin s' → series m E.Q,
    (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c i) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c i) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f) ∧
    f = ∑ i, comparison (fun l => map (E.i : P →+* E.Q) (T.restriction (w l))) (c i) * b' i

def IsTateFinite : Prop := AllSemistableModels k p fun {_ P _ _ _ _ _ _ _ _ _ _} T => ∀ E : FieldExtensionData k P, Nonempty (TateFinitenessData T E)

def muOrbit : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
    (P K' Kc Pc : Subfield H) (m : ℕ) (w : Fin m → H) (y : H), HullDynamics.IsMaximallyComplete P → K' ≤ P →
    Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K' → Cardinal.mk K' < Cardinal.mk (residue P) →
    Cardinal.aleph0 < Cardinal.mk (residue P) → GaussLemma P w →
    (Kc : Set H) = closure (Rationality K' w : Set H) → IsAlgebraic Kc y →
    (Pc : Set H) = closure (Rationality P w : Set H) →
    ∀ (mc fc : ℕ → MvPowerSeries (Fin m) P),
      (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (mc i) ∧ evalAt w (map P.subtype (mc i)) = ((minpoly Kc y).coeff i : Kc)) →
      (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (fc i) ∧ (∀ I, ‖coeff I (fc i)‖ ≤ 1) ∧
        evalAt w (map P.subtype (fc i)) = ((minpoly Pc y).coeff i : Pc)) →
      ∀ (ω : Fin m → P) (ρ : P), (∀ l, ‖ω l‖ ≤ 1) →
        ∑ i ∈ Finset.range ((minpoly Kc y).natDegree + 1), evalAt ω (mc i) * ρ ^ i = 0 →
        ∃ σ : P ≃+* P, (∀ x, ‖σ x‖ = ‖x‖) ∧ (∀ x : P, (x : H) ∈ K' → σ x = x) ∧
          ∑ i ∈ Finset.range ((minpoly Pc y).natDegree + 1),
            evalAt ω (map (σ : P →+* P) (fc i)) * ρ ^ i = 0

def ambientAlgebraPoint : Prop := AllSemistableModels k p fun {_ P _ _ _ _ _ _ _ _ _ m} T => ∀ (A : Subring P),
  (A : Set P) = T.toReductionSetting.ambientAlgebra → ∀ (E : FieldExtensionData k P) (χ : A →+* E.Q), (∀ y, ‖χ y‖ ≤ ‖(y : P)‖) →
    (∀ y : A, (y : P) ∈ T.K' → χ y = E.i y) →
    ∃ σ : E.Q ≃ₐ[k] E.Q, IsIsoOver (E.i '' T.K') σ ∧ ∃ z : Fin m → E.Q, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ (y : A) (x : T.KK), (x : P) = y → χ y = σ (evalAt z (map (E.i : P →+* E.Q) (T.restriction x)))

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
