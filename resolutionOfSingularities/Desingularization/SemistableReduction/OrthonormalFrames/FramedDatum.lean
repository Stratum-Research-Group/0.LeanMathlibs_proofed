import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesModels
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.StableArcs
import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

def IsSmallSet {P : Type u} [NormedField P] [IsUltrametricDist P] (S : Set P) : Prop :=
  Cardinal.mk S < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)

structure BigIsometricExtension (k P : Type u) [Field k] [NormedField P] [Algebra k P] where
  Q : Type u
  [instNormedField : NormedField Q]
  [um : IsUltrametricDist Q]
  [instAlgebra : Algebra k Q]
  big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q
  i : P →ₐ[k] Q
  iso : ∀ x, ‖i x‖ = ‖x‖
attribute [instance] BigIsometricExtension.instNormedField BigIsometricExtension.um BigIsometricExtension.instAlgebra

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

noncomputable def extendVars (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  subst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) f

noncomputable def frameCoeff (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun J => coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) f

noncomputable def restrictFiberAt (hj : j ≤ n) (a : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P :=
  fun I => Desingularization.NonarchimedeanAnalysis.evalTsum a (frameCoeff hj f I)

variable (S : PowerSeriesModel p ι t j) (hj : j ≤ n)

noncomputable def baseMap (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  frameCoeff hj (S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) 0

noncomputable def fiberCombinationSupNorm (a : Fin j → P) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) : ℝ :=
  Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictFiberAt hj a (S.Φ (h s)))

noncomputable def tensorSupNorm {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) : ℝ :=
  Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, extendVars hj (c s) * S.Φ (h s))

def SameBaseValue (a a' : Fin j → P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (baseMap S hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (baseMap S hj m)

def HasSameFiberSupNorms (a a' : Fin j → P) : Prop :=
  SameBaseValue S hj a a' ∧ ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M), fiberCombinationSupNorm S hj a c h = fiberCombinationSupNorm S hj a' c h

def IsDeckTransformation (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap S hj m) = baseMap S hj m) ∧
  ∀ (r : ℕ) (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) →
    tensorSupNorm S hj (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (c s)) h = tensorSupNorm S hj c h

def DeckTransformationsFinite : Prop := {δ | IsDeckTransformation S hj δ}.Finite

inductive DiscQuotientKind | top | inv | flat

def DiscQuotientRel : DiscQuotientKind → (Fin j → P) → (Fin j → P) → Prop
  | .top => fun a a' => Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ a = a'
  | .inv => HasSameFiberSupNorms S hj
  | .flat => SameBaseValue S hj

def IsBaseChange (E : BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp ι) t j) : Prop :=
  S'.M = S.M ∧ ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map (E.i : P →+* E.Q) (S.Φ h)

structure IsQuotientCoordinates (κ : DiscQuotientKind) (w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop where
  quot : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w
  tow : ∃ r, UniversalPolydiscs.IsArtinSchreierTower p r w
  fac : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ baseMap S hj m = subst w (β' m)
  sep : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) ↔ DiscQuotientRel S hj κ a a')
  sepE : ∀ (E : BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp ι) t j), IsBaseChange S E S' → ∀ a a' : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
    ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E.i : P →+* E.Q) (w m))) ↔
      DiscQuotientRel S' hj κ a a')

def HasQuotientCoordinates (κ : DiscQuotientKind) : Prop := ∃ w β', IsQuotientCoordinates S hj κ w β'
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure PolydiscHull (η : K →ₐ[k] P) (M B₀ : IntermediateField k K) (m : ℕ) where
  ex : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P
  restr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)
  const : ∀ h : M, constantCoeff (ex h) = η h
  cls : ∀ h : M, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖
  base : ∀ h : M, (h : K) ∈ B₀ → ex h = C (η h)
  coord : ∀ l, (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ∈ Submodule.span P (Set.range ex)
  trans : ∀ (E : BigIsometricExtension k P) (z : Fin m → E.Q), (∀ l, ‖z l‖ ≤ 1) → ∃ g : E.Q ≃ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
    (∀ h : M, g (E.i (η h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (ex h))) ∧
    ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • map (E.i : P →+* E.Q) (ex (h s))) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (ex (h s)))
  inv : ∀ (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q), IsIsometryFixing (Set.range fun h : M => E.i (η h)) g →
    ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • map (E.i : P →+* E.Q) (ex (h s))) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (ex (h s)))

structure TangentSetting [IsUltrametricDist P] (p : ℕ) (η : K →ₐ[k] P) (n n' j : ℕ) where
  B₀ : IntermediateField k K
  P₀ : Subfield P
  K' : Subfield P
  KK : Subfield P
  P₀_k : ∀ c : k, algebraMap k P c ∈ P₀
  P₀_perf : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x
  P₀_onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r
  le₁ : P₀ ≤ K'
  le₂ : K' ≤ KK
  B₀_le : ∀ h ∈ B₀, η h ∈ K'
  L_le : ∀ h, η h ∈ KK
  sph : Desingularization.AbsorbingWords.SphericallyComplete K'
  closed : IsClosed (KK : Set P)
  small : IsSmallSet (KK : Set P)
  u : Fin j → K'
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u
  ε : Fin n ⊕ Fin n' → KK
  opbK : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε
  taylor : KK →+* MvPowerSeries (Fin n ⊕ Fin n') P
  constantCoeff_taylor : ∀ x, constantCoeff (taylor x) = x
  taylor_ambientCoords : ∀ m, taylor (ε m) = C (ε m : P) + X m
  norm_coeff_taylor_le : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
  Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P
  vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ
  taylor_map_eq_subst : ∀ h, taylor ⟨η h, L_le h⟩ = subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') P)) (Φ h)
  st : Fin j → MvPowerSeries (Fin n ⊕ Fin n') P
  st_eq : ∀ i, st i = taylor ⟨u i, le₂ (u i).2⟩ - C ((u i : K') : P)
  st_iso : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst st g : MvPowerSeries (Fin n ⊕ Fin n') P) = Desingularization.NonarchimedeanAnalysis.supNorm g
  st_surj : ∀ (E : BigIsometricExtension k P) (z : Fin j → E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ a : Fin n ⊕ Fin n' → E.Q, (∀ m, ‖a m‖ < 1) ∧
    ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (st i)) = z i
  act : ∀ (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q), IsIsometryFixing (Set.range fun h => E.i (η h)) g →
    ∃ (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') E.Q) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q),
      (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (taylor ⟨η h, L_le h⟩)) =
        map (E.i : P →+* E.Q) (taylor ⟨η h, L_le h⟩)) ∧
      ∀ i, subst τ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (st i)) =
        subst (fun i' => map (E.i : P →+* E.Q) (st i')) (σ i)
  grB : ∀ (h : K) (N : ℕ), h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K), (∀ s, b s ∈ B₀) ∧
    (∀ s, ‖η (b s * a s ^ p ^ N)‖ ≤ ‖η h‖) ∧ ‖η (h - ∑ s, b s * a s ^ p ^ N)‖ < ‖η h‖
  prim : ∀ x ∈ K' ⊔ η.fieldRange.toSubfield, ∀ g : Polynomial P, (∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) →
    ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 → ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ K', ‖x - c‖ < 1

variable [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

structure HullSetting (p : ℕ) (η : K →ₐ[k] P) (n n' j m : ℕ) extends TangentSetting p η n n' j where
  big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P
  trd : Algebra.trdeg B₀ K ≤ m
  nK : (n : Cardinal.{u}) = Algebra.trdeg k K
  ysep : ∃ y : Fin m → K, AlgebraicIndependent B₀ y ∧
    ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (Set.range y)) g
  H : PolydiscHull η ⊤ B₀ m
  lift : Fin n ⊕ Fin n' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P
  lift_int : ∀ a, CoeffsNormLeOne (lift a) ∧ constantCoeff (lift a) = 0
  lift_L : ∀ h : K, subst lift (taylor ⟨η h, L_le h⟩) = H.ex ⟨h, trivial⟩
  lift_st : ∀ i, subst lift (st i) = (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  indep : ∃ y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P,
    (∀ l, y l ∈ Submodule.span K' (Set.range H.ex) ∧ CoeffsNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G)

def HullSetting.HasCountableHullParametrization {m : ℕ} (T : HullSetting p η n n' j m) : Prop :=
  ∀ E : BigIsometricExtension k P, ∃ S : Set (K →ₐ[k] E.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E.Q,
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E.i (η h)) Q → (∀ h ∈ T.B₀, Q h = E.i (η h)) → ∃ Q' ∈ S, ∃ g : E.Q ≃ₐ[k] E.Q,
      Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (E.i (η h)) = Q' h) ∧ ∃ z : Fin m → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧
        ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)))

def TangentSetting.adjoinClosure (T : TangentSetting p η n n' j) : Set P :=
  closure (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P)

structure OrthonormalFlagFrame (T : TangentSetting p η n n' j) where
  M : ℕ
  h : Fin M → K
  A : Matrix (Fin M) (Fin M) P
  A_mem : ∀ a l, A a l ∈ T.K'
  diag : ∀ a, A a a ∈ T.P₀ ∧ A a a ≠ 0
  tri : ∀ a l, a < l → A a l = 0
  one : ∃ a : Fin M, (a : ℕ) = 0 ∧ h a = 1
  x : Fin M → P
  x_eq : ∀ a, x a = ∑ l, A a l * η (h l)
  x_le : ∀ a, ‖x a‖ ≤ 1
  orth : ∀ c : Fin M → P, (∀ a, c a ∈ T.K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * x b‖
  aff : ∀ y ∈ T.adjoinClosure, ∃ c : MvPowerSeries (Fin M) P, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, coeff I c ∈ T.K' ∧ ‖coeff I c‖ ≤ ‖y‖) ∧
    Desingularization.NonarchimedeanAnalysis.evalTsum x c = y
  gen : ∀ g : K, ∃ b : K, b ≠ 0 ∧
    η b ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (h l)) ∧
    η (g * b) ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (h l))
  N : ℕ
  rel : ∀ G : MvPolynomial (Fin M) P, (∀ I, G.coeff I ∈ T.K' ∧ ‖G.coeff I‖ ≤ 1) →
    ‖MvPolynomial.eval x G‖ < 1 → ∃ (r : ℕ) (R H : Fin r → MvPolynomial (Fin M) P),
      (∀ s I, (R s).coeff I ∈ T.K' ∧ ‖(R s).coeff I‖ ≤ 1 ∧ (H s).coeff I ∈ T.K' ∧ ‖(H s).coeff I‖ ≤ 1) ∧
      (∀ s, (R s).totalDegree ≤ N ∧ MvPolynomial.eval x (R s) = 0) ∧
      ∀ I, ‖(G - ∑ s, H s * R s).coeff I‖ < 1

def UnitBallCovered {m : ℕ} (T : HullSetting p η n n' j m) (F : OrthonormalFlagFrame T.toTangentSetting) : Prop :=
  ∀ (E : BigIsometricExtension k P) (Q : K →ₐ[k] E.Q), (∀ h ∈ T.B₀, Q h = E.i (η h)) →
    (∀ (r : ℕ) (g : Fin r → K) (G : MvPolynomial (Fin r) P), (∀ I, G.coeff I ∈ T.K') →
      MvPolynomial.eval (fun l => η (g l)) G = 0 →
      MvPolynomial.eval₂ (E.i : P →+* E.Q) (fun l => Q (g l)) G = 0) →
    (∀ a, ‖∑ l, E.i (F.A a l) * Q (F.h l)‖ ≤ 1) →
    ∃ σ : E.Q ≃ₐ[k] E.Q, IsIsometryFixing (E.i '' T.K') σ ∧ ∃ z : Fin m → E.Q, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ h : K, Q h = σ (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)))

def TangentSetting.OrthonormalPreserved (T : TangentSetting p η n n' j) : Prop :=
  ∀ (r : ℕ) (y : Fin r → T.KK), (∀ s, (y s : P) ∈ T.adjoinClosure ∧ ‖y s‖ ≤ 1) →
    (∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖) →
    ∀ (E : BigIsometricExtension k P) (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) → ∀ s, Desingularization.NonarchimedeanAnalysis.supNorm (c s) ≤
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (fun i => map (E.i : P →+* E.Q) (T.st i)) (c b) * map (E.i : P →+* E.Q) (T.taylor (y b)))

structure FramedDatum {T : TangentSetting p η n n' j} (F : OrthonormalFlagFrame T) where
  Fr : UnipotentFrames.TriangularFrame p T.K'
  em : Fr.m = F.M
  ej : Fr.j = j
  P_eq : ∀ x : T.K', x ∈ Fr.P ↔ (x : P) ∈ T.P₀
  u_eq : ∀ i, Fr.u i = T.u (Fin.cast ej i)
  M_eq : ∀ a l, (Fr.M a l : P) = F.A (Fin.cast em a) (Fin.cast em l)
  I_eq : ∀ G : MvPolynomial (Fin Fr.m) T.K', G ∈ Submodule.span T.K' Fr.I ↔ G.totalDegree ≤ F.N ∧
    MvPolynomial.eval₂ T.K'.subtype (fun l => η (F.h (Fin.cast em l))) G = 0
  r : ℕ
  b : Fin r → T.K'
  B_eq : ∀ x : T.K', x ∈ Fr.B ↔ (x : P) ∈ Subfield.closure (η '' T.B₀ ∪ Set.range fun s => (b s : P))
  b_sep : ∀ s, ∃ f : Polynomial K, f.Monic ∧ (∀ i, f.coeff i ∈ T.B₀) ∧ f.Separable ∧
    f.eval₂ (η : K →+* P) (b s) = 0

def FramedDatum.IsWound {T : TangentSetting p η n n' j} {F : OrthonormalFlagFrame T} (Δ : FramedDatum F) : Prop := Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.IsWound (UnipotentFrames.initialReductions Δ.Fr.M Δ.Fr.I)
end

end Desingularization.SemistableReduction.AffinoidFrames
