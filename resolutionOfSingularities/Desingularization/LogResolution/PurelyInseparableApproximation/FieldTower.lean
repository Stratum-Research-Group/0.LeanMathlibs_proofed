import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.LogResolution.IsometricExtensions.HomogeneousPolydiscTangent
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

structure FieldTower (S : TangentModelData p ι t j) (hj : j ≤ n) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (E : BigIsometricExtension k P) where
  η : K →ₐ[k] E.Q
  K' : Subfield E.Q
  KK : Subfield E.Q
  le₁ : ∀ c, E.i c ∈ K'
  le₂ : K' ≤ KK
  sph : Desingularization.AbsorbingWords.SphericallyComplete K'
  small : CardLtResidueField (KK : Set E.Q)
  u : Fin j → K'
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u
  O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
  O_eq : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f
  ξ : O →+* E.Q
  ξ_iso : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
  ξ_C : ∀ c, ξ (algebraMap P O c) = E.i c
  ξ_L : ∀ (h : S.M) (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = S.Φ h → ξ f = η h
  K'_O : ∀ (f : O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst w g) → ξ f ∈ K'
  K'_imm : ∀ x ∈ K', x ≠ 0 → ∃ (a b : O) (g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧
    (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst w g) ∧ (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst w g') ∧ ‖x - ξ a / ξ b‖ < ‖x‖
  u_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (w i) → (u i : E.Q) = ξ f
  Kj : Subfield E.Q
  KKj : Subfield E.Q
  Kj_eq : Kj = K' ⊔ Subfield.closure {x | ∃ (f : O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj g ∧ x = ξ f}
  Kj_sph : Desingularization.AbsorbingWords.SphericallyComplete Kj
  uj : Fin j → Kj
  uj_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = X (Fin.castLE hj i) → (uj i : E.Q) = ξ f
  opbj : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p uj
  KKj_closed : IsClosed (KKj : Set E.Q)
  Kj_le : Kj ≤ KKj
  O_le : ∀ f, ξ f ∈ KKj
  KK_eq : KK = KKj ⊔ η.fieldRange.toSubfield
  εj : Fin n → KKj
  εj_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = X i → (εj i : E.Q) = ξ f
  opbKj : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p εj
  ζ : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → KKj
  ζ_add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  ζ_mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  ζ_iso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1
  ζ_C : ∀ (c : Kj) f, f.1 = C c → (ζ f : E.Q) = c
  ζ_O : ∀ (g : O) f, (∀ I (a : O), (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (fiberCoeff hj g I) → ((coeff I f.1 : Kj) : E.Q) = ξ a) →
    (ζ f : E.Q) = ξ g
  ζ_dense : ∀ (x : KKj) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e
  rad : ∃ (d e : ℕ) (b : Fin d → E.Q), (∀ i, b i ∈ Kj ∧ ‖b i‖ ≤ 1 ∧ ∃ c ∈ K', ‖b i ^ p ^ e - c‖ < 1) ∧
    (∀ x ∈ Kj, ∃ c : Fin d → E.Q, (∀ i, c i ∈ K') ∧ x = ∑ i, c i * b i) ∧
    ∀ c : Fin d → E.Q, (∀ i, c i ∈ K') → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖

structure TaylorData {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} (L : FieldTower S₀ hj w₀ E) where
  iso : ∀ h, ‖L.η h‖ = ‖ι h‖
  closed : IsClosed (L.KK : Set E.Q)
  L_le : ∀ h, L.η h ∈ L.KK
  ε : Fin n ⊕ Fin 0 → L.KK
  opbK : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε
  taylor : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  constantCoeff_taylor : ∀ x, constantCoeff (taylor x) = x
  taylor_ambientCoord : ∀ m, taylor (ε m) = C (ε m : E.Q) + X m
  norm_coeff_taylor_le : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
  Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q
  vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p L.η Φ
  taylor_pointEmbedding : ∀ h, taylor ⟨L.η h, L_le h⟩ = subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Φ h)
  st' : Fin j → MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  st_eq : ∀ i, st' i = taylor ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)
  S : TangentModelData p L.η t j
  M_eq : S.M = S₀.M
  Φ_eq : ∀ (h : S₀.M) (h' : S.M) I (f : L.O), (h' : K) = h → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I (S₀.Φ h) →
    coeff I (S.Φ h') = L.ξ f
  tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q
  tayj_c : ∀ x, constantCoeff (tayj x) = x
  tayj_ε : ∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m
  tayj_le : ∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖
  c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  c_int : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0
  taylor_eq_subst_coordChange : ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), taylor ⟨x, hx⟩ = subst c (tayj x)
  w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q
  β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q
  fac : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ baseMap S hj m = subst w (β' m)
  w_eq : ∀ i, st' i = subst c (baseToAll hj (w i))
  tay' : L.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q
  tay'_c : ∀ x, constantCoeff (tay' x) = x
  tay'_u : ∀ m, tay' (L.u m) = C (L.u m : E.Q) + X m
  tay'_le : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖
  tay'_eq : ∀ x : L.K', taylor ⟨x, L.le₂ x.2⟩ = subst st' (tay' x)
  c_rad : ∃ c' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q, ArtinSchreierFlows.IsRadicialSubst p c' ∧
    ∀ m, c m = subst (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (c' m)
  tow : ∀ r, FiberSystems.IsArtinSchreierTower p r w₀ → FiberSystems.IsArtinSchreierTower p r w
end

variable (k : Type u) [Field k] (p : ℕ)

def AmalgamationOrthonormalBasis : Prop :=
  ∀ (E' E N : Type u) [NormedField E'] [NormedField E] [NormedField N] [IsUltrametricDist E]
    [IsUltrametricDist N] [CharP E' p] (σ : E' →+* E) (f : E' →+* N) (d j : ℕ) (b : Fin d → E) (u : Fin j → E),
    FiberSystems.IsIsometric σ → FiberSystems.IsIsometric f → Desingularization.AbsorbingWords.SphericallyComplete N → (∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖) →
    (∀ i, ‖b i‖ ≤ 1) → (∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i) →
    (∀ (c : Fin d → E') i, ‖c i‖ ≤ ‖∑ i', σ (c i') * b i'‖) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (f' : E →+* H) (σ' : N →+* H),
      FiberSystems.IsIsometric f' ∧ FiberSystems.IsIsometric σ' ∧ f'.comp σ = σ'.comp f ∧ Desingularization.AbsorbingWords.SphericallyComplete H ∧ Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => f' (u i)) ∧
      (∀ x, ∃ c : Fin d → N, x = ∑ i, σ' (c i) * f' (b i)) ∧
      ∀ (c : Fin d → N) i, ‖c i‖ ≤ ‖∑ i', σ' (c i') * f' (b i')‖

def CompletedBoundedSeriesFieldExists : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (σ τ : Type) [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] (u : τ → N), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (_ : CompleteSpace H)
      (O : Subring (MvPowerSeries σ N)) (ζ : O →+* H) (z : σ → O), (∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) ∧
      (∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N)) ∧ (∀ m, (z m : MvPowerSeries σ N) = X m) ∧
      (∀ (x : H) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e) ∧
      ∀ c : τ → O, (∀ i, (c i : MvPowerSeries σ N) = C (u i)) →
        Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun i => ζ (c i)) fun m => ζ (z m))

def ForallInductionState (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {ι : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} (_hj : j ≤ n) (_S : TangentModelData p ι t j),
    QuotientKind → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S : TangentModelData p ι t j) (κ : QuotientKind) (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ g, ‖ι g‖ = v g) → ValuedPBasisFrame k p v G t s e' → s ≤ j →
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → S.HasNormDetectingFibers → (Cardinal.mk (Set.range ι) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) →
    Desingularization.LogResolution.AlgClosedValuedFields.HasFiberCloseToConstant k p S s e' →
    IsQuotientCoordinates S hj κ w β → X hj S κ w

def FieldDataExists : Prop := ForallInductionState k p fun {_ P _ _ _ _ _ _ _ _ _} hj S _ w => ∀ E₁ : BigIsometricExtension k P,
  ∃ (E : BigIsometricExtension k P) (e : E₁.Q →ₐ[k] E.Q), FiberSystems.IsIsometric e ∧ (∀ c, e (E₁.i c) = E.i c) ∧ Nonempty (FieldTower S hj w E)
def TaylorDataExists : Prop := ForallInductionState k p fun hj S _ w => ∀ E (L : FieldTower S hj w E), Nonempty (TaylorData L)
def TaylorDataConjugate : Prop := ForallInductionState k p fun {K _ _ _ _ _ _ ι _ _ _} hj S _ w => ∀ E (L : FieldTower S hj w E) (_ : TaylorData L),
  ∃ g : E.Q ≃ₐ[k] E.Q, FiberSystems.IsIsometric g ∧ ∀ h : K, g (E.i (ι h)) = L.η h
def StateConjugateTriangular : Prop :=
  ∀ (K Q : Type u) [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (η η' : K →ₐ[k] Q)
    (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (S : TangentModelData p η t j) (S' : TangentModelData p η' t j) (g : Q ≃ₐ[k] Q),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → HasFinitePBasis K → IsSeparatingBasis k t → S'.M = S.M → FiberSystems.IsIsometric g → (∀ h, g (η h) = η' h) →
    CardLtResidueField (Set.range η) →
    ∃ (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), FiberSystems.IsAutFixingOrigin τ ∧ FiberSystems.IsAutFixingOrigin σ ∧
      (∀ m, τ (Fin.castLE hj m) = baseToAll hj (σ m)) ∧
      (∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (map (g : Q →+* Q) (S.Φ h))) ∧
      (S.HasNormDetectingFibers → S'.HasNormDetectingFibers) ∧
      ∀ κ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (QuotientRel S' hj κ a a' ↔
        QuotientRel S hj κ (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m))) fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ m)))
def StateBaseChangeExists : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (S : TangentModelData p η t j)
  (E : BigIsometricExtension k P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → ∃ S' : TangentModelData p (E.i.comp η) t j, IsBaseChange S E S' ∧ (S.HasNormDetectingFibers → S'.HasNormDetectingFibers)
def TaylorDataTransportsState : Prop := ForallInductionState k p fun hj S κ w => (κ = .inv → DeckTransformProperties S hj) →
  ∀ E (L : FieldTower S hj w E) (Y : TaylorData L), Y.S.HasNormDetectingFibers ∧ IsQuotientCoordinates Y.S hj κ Y.w Y.β'
def TowerInvariantFactors : Prop :=
  ∀ (j : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → FiberSystems.IsArtinSchreierTower p r w → ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
    (∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) → Desingularization.NonarchimedeanAnalysis.evalTsum a f = Desingularization.NonarchimedeanAnalysis.evalTsum a' f) →
    ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f = subst w g
end Desingularization.LogResolution.DeckTransformations
