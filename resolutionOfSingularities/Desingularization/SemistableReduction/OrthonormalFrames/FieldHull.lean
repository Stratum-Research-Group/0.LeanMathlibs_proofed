import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.OrthonormalFrames.FieldTower
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

structure TaylorData.ProjectionSurjective (Y : TaylorData L) : Prop where
  st_iso : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst Y.st' g : MvPowerSeries (Fin n ⊕ Fin 0) E.Q) = Desingularization.NonarchimedeanAnalysis.supNorm g
  st_surj : ∀ (E' : BigIsometricExtension k E.Q) (z : Fin j → E'.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ a : Fin n ⊕ Fin 0 → E'.Q, (∀ m, ‖a m‖ < 1) ∧
    ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.st' i)) = z i

structure TaylorData.AutomorphismLift (Y : TaylorData L) : Prop where
  act : ∀ (E' : BigIsometricExtension k E.Q) (g : E'.Q ≃ₐ[k] E'.Q), IsIsometryFixing (Set.range fun h => E'.i (L.η h)) g →
    ∃ (τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E'.Q),
      (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (map ((g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q)) (Y.taylor ⟨L.η h, Y.L_le h⟩)) =
        map (E'.i : E.Q →+* E'.Q) (Y.taylor ⟨L.η h, Y.L_le h⟩)) ∧
      ∀ i, subst τ (map ((g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q)) (Y.st' i)) =
        subst (fun i' => map (E'.i : E.Q →+* E'.Q) (Y.st' i')) (σ i)

structure TaylorData.HenselApproximation (Y : TaylorData L) : Prop where
  grB : ∀ (h : K) (N : ℕ), h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K), (∀ s, b s ∈ adjoinInitial k t j) ∧
    (∀ s, ‖L.η (b s * a s ^ p ^ N)‖ ≤ ‖L.η h‖) ∧ ‖L.η (h - ∑ s, b s * a s ^ p ^ N)‖ < ‖L.η h‖
  prim : ∀ x ∈ L.K' ⊔ L.η.fieldRange.toSubfield, ∀ g : Polynomial E.Q, (∀ i, g.coeff i ∈ L.K' ∧ ‖g.coeff i‖ ≤ 1) →
    ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 → ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ L.K', ‖x - c‖ < 1

structure TaylorData.SmoothModelHull (Y : TaylorData L) where
  Hj : PolydiscHull L.η Y.S.M (adjoinInitial k t j) (n - j)
  Hj_over : ∃ e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ∃ Ψ : Y.S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q, HasResiduePolydisc Hj Ψ ∧
    ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFrameVariables (j := j) (Y.S.Φ h))
  hull_norm_le_supN : ∀ (r : ℕ) (h : Fin r → Y.S.M) (A : Matrix (Fin r) (Fin r) L.Kj),
    (∀ (y : Fin r → L.Kj) a, ‖y a‖ ≤ ‖∑ b, (y b : E.Q) * ∑ l, (A b l : E.Q) * L.η (h l)‖) →
    ∀ (y : Fin r → E.Q) a, ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : E.Q) • Hj.ex (h l))

structure TaylorData.FullHull (Y : TaylorData L) where
  H : PolydiscHull L.η ⊤ (adjoinInitial k t j) (n - j)
  lift : Fin n ⊕ Fin 0 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q
  lift_int : ∀ a, CoeffsNormLeOne (lift a) ∧ constantCoeff (lift a) = 0
  lift_L : ∀ h : K, subst lift (Y.taylor ⟨L.η h, Y.L_le h⟩) = H.ex ⟨h, trivial⟩
  lift_st : ∀ i, subst lift (Y.st' i) = (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q)
  ovr : ∃ Ψ, HasResiduePolydisc H Ψ ∧ IsUniversalPolydisc L.η ⊤ (adjoinInitial k t j) Ψ

def TaylorData.FullHull.HasIndependentCoordinates {Y : TaylorData L} (Z : Y.FullHull) : Prop :=
  ∃ y : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q,
    (∀ l, y l ∈ Submodule.span L.K' (Set.range Z.H.ex) ∧ CoeffsNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Fin (n - j)) E.Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G)

def TaylorData.FullHull.IsCountablyCovering {Y : TaylorData L} (Z : Y.FullHull) : Prop :=
  ∀ E' : BigIsometricExtension k E.Q, ∃ S : Set (K →ₐ[k] E'.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E'.Q,
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E'.i (L.η h)) Q → (∀ h ∈ adjoinInitial k t j, Q h = E'.i (L.η h)) → ∃ Q' ∈ S, ∃ g : E'.Q ≃ₐ[k] E'.Q,
      Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (E'.i (L.η h)) = Q' h) ∧ ∃ z : Fin (n - j) → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧
        ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E'.i : E.Q →+* E'.Q) (Z.H.ex ⟨h, trivial⟩)))

end

variable (k : Type u) [Field k] (p : ℕ)

def LayersProjectionSurjective : Prop := ForallTowerState k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TaylorData L), Y.ProjectionSurjective
def LayersHaveAutomorphismLift : Prop := ForallTowerState k p fun hj S κ w => ∀ E (L : FieldTower S hj w E) (Y : TaylorData L),
  IsQuotientCoordinates Y.S hj κ Y.w Y.β' → Y.AutomorphismLift
def HullTransportToConjugate : Prop := ForallValuedFieldPoint k fun {K P _ _ _ _ _} _ ι => ∀ (M B₀ : IntermediateField k K) (m : ℕ)
  (E₁ E : BigIsometricExtension k P) (e : E₁.Q →ₐ[k] E.Q) (g : E.Q ≃ₐ[k] E.Q) (η : K →ₐ[k] E.Q) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  (H : PolydiscHull (E₁.i.comp ι) M B₀ m) (Ψ₁ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E₁.Q) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q),
  UniversalPolydiscs.IsIsometric e → (∀ c, e (E₁.i c) = E.i c) → UniversalPolydiscs.IsIsometric g → (∀ h, g (E.i (ι h)) = η h) → IsUniversalPolydisc ι M B₀ Ψ →
  (∀ h, Ψ₁ h = map (E₁.i : P →+* E₁.Q) (Ψ h)) → HasResiduePolydisc H Ψ₁ → IsUniversalPolydisc η M B₀ Ψ' →
  ∃ H' : PolydiscHull η M B₀ m, HasResiduePolydisc H' Ψ'
def HasHullsOver {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {ι : K →ₐ[k] P} {n : ℕ}
    {t : Fin n → K} {j : ℕ} (S : PowerSeriesModel p ι t j) (E : BigIsometricExtension k P) : Prop :=
  ∀ (M : IntermediateField k K) (η : K →ₐ[k] E.Q) (g : E.Q ≃ₐ[k] E.Q) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q),
    (M = S.M ∨ M = ⊤) → UniversalPolydiscs.IsIsometric g → (∀ h, g (E.i (ι h)) = η h) → IsUniversalPolydisc η M (adjoinInitial k t j) Ψ' →
    ∃ H' : PolydiscHull η M (adjoinInitial k t j) (n - j), HasResiduePolydisc H' Ψ'
def ExistsHullExtension : Prop := ForallTowerState k p fun {_ P _ _ _ _ _ _ _ _ _} _ S _ _ => ∃ E₁ : BigIsometricExtension k P,
  ∀ (E : BigIsometricExtension k P) (e : E₁.Q →ₐ[k] E.Q), UniversalPolydiscs.IsIsometric e → (∀ c, e (E₁.i c) = E.i c) → HasHullsOver k p S E
def ExistsSmoothModelHull : Prop := ForallTowerState k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TaylorData L), HasHullsOver k p S E →
  Nonempty Y.SmoothModelHull
def ExistsCountableFullFieldHull : Prop := ForallTowerState k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TaylorData L), HasHullsOver k p S E →
  ∃ Z : Y.FullHull, Z.IsCountablyCovering
def LayersHaveHenselApproximation : Prop := ForallTowerState k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TaylorData L), Y.HenselApproximation
def FullHullsHaveIndependentCoordinates : Prop := ForallTowerState k p fun hj S _ w => ∀ E (L : FieldTower S hj w E) (Y : TaylorData L) (_ : Y.SmoothModelHull) (Z : Y.FullHull),
  Z.HasIndependentCoordinates

end Desingularization.SemistableReduction.AffinoidFrames
