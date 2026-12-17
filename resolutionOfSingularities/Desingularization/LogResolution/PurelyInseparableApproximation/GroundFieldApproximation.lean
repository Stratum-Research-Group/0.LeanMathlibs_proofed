import Desingularization.LogResolution.UniformizationStates.TangentModels
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.LogResolution.UniformizationStates.TriangularFrames
import Desingularization.LogResolution.UniformizationStates.FrameMatrices
import Desingularization.LogResolution.UniformizationStates.ConvergentArcs
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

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

noncomputable def baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  subst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) f

noncomputable def fiberCoeff (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun J => coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) f

noncomputable def restrictToFiberAt (hj : j ≤ n) (a : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P :=
  fun I => Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj f I)

variable (S : TangentModelData p ι t j) (hj : j ≤ n)

noncomputable def baseMap (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fiberCoeff hj (S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) 0

noncomputable def blockNorm (a : Fin j → P) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) : ℝ :=
  Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFiberAt hj a (S.Φ (h s)))

noncomputable def tensorNorm {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) : ℝ :=
  Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, baseToAll hj (c s) * S.Φ (h s))

def SameBetaValues (a a' : Fin j → P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (baseMap S hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (baseMap S hj m)

def SameBlock (a a' : Fin j → P) : Prop :=
  SameBetaValues S hj a a' ∧ ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M), blockNorm S hj a c h = blockNorm S hj a' c h

def IsDeckTransformation (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap S hj m) = baseMap S hj m) ∧
  ∀ (r : ℕ) (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) →
    tensorNorm S hj (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (c s)) h = tensorNorm S hj c h

def DeckTransformationsFinite : Prop := {δ | IsDeckTransformation S hj δ}.Finite

inductive QuotientKind | top | inv | flat

def QuotientRel : QuotientKind → (Fin j → P) → (Fin j → P) → Prop
  | .top => fun a a' => Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ a = a'
  | .inv => SameBlock S hj
  | .flat => SameBetaValues S hj

def IsBaseChange (E : BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp ι) t j) : Prop :=
  S'.M = S.M ∧ ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map (E.i : P →+* E.Q) (S.Φ h)

structure IsQuotientCoordinates (κ : QuotientKind) (w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop where
  quot : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w
  tow : ∃ r, FiberSystems.IsArtinSchreierTower p r w
  fac : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ baseMap S hj m = subst w (β' m)
  sep : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) ↔ QuotientRel S hj κ a a')
  sepE : ∀ (E : BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp ι) t j), IsBaseChange S E S' → ∀ a a' : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
    ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E.i : P →+* E.Q) (w m))) ↔
      QuotientRel S' hj κ a a')

def HasQuotientCoordinates (κ : QuotientKind) : Prop := ∃ w β', IsQuotientCoordinates S hj κ w β'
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

structure GroundFieldApproximation (p : ℕ) (η : K →+* P) (K' : Subfield P) where
  kap : Subfield K
  e : ℕ
  s : Fin e → kap
  pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s
  fg : ∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤
  kap_triv : ∀ c ∈ kap, c ≠ 0 → ‖η c‖ = 1
  a : ℕ
  kst : Subfield K
  e0 : ℕ
  e'' : ℕ
  s0 : Fin e0 → kst
  ss : Fin e'' → kst
  pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)
  fin : ∃ S : Finset K, Subfield.closure ((kst : Set K) ∪ (S : Set K)) = ⊤
  triv : ∀ c ∈ kst, c ≠ 0 → ‖η c‖ = 1
  al : kst →+* K'
  al_le : ∀ c, ‖(al c : P)‖ ≤ 1
  al_s0 : ∀ i, (al (s0 i) : P) = η (s0 i)
  ρ : ℝ
  ρ0 : ℝ
  ρ_lt : ρ < 1
  ρ0_lt : ρ0 < 1
  al_ss : ∀ b, ‖η (ss b) - al (ss b)‖ ≤ ρ
  al_lnk : ∀ c : kst, ‖η c - al c‖ ≤ ρ0
  kapq_le : ∀ c ∈ kap, c ^ p ^ a ∈ kst
  kst_le_kap : kst ≤ kap

structure UltrametricSetting [IsUltrametricDist P] (p : ℕ) (η : K →ₐ[k] P) (n n' j : ℕ) where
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
  small : CardLtResidueField (KK : Set P)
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
      (∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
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
  l : ℕ
  tb : Fin l → K
  B0_eq : B₀ = IntermediateField.adjoin k (Set.range tb)
  an : GroundFieldApproximation p η.toRingHom K'
  s0_mem : ∀ i, ∃ i', (an.s0 i : K) = tb i'

variable [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

structure SettingWithHull (p : ℕ) (η : K →ₐ[k] P) (n n' j m : ℕ) extends UltrametricSetting p η n n' j where
  big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P
  trd : True
  nK : n = l + m
  ysep : ∃ y : Fin m → K, Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)
  H : PolydiscHull η ⊤ B₀ m
  lift : Fin n ⊕ Fin n' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P
  lift_int : ∀ a, CoeffNormLeOne (lift a) ∧ constantCoeff (lift a) = 0
  lift_L : ∀ h : K, subst lift (taylor ⟨η h, L_le h⟩) = H.ex ⟨h, trivial⟩
  lift_st : ∀ i, subst lift (st i) = (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  indep : ∃ y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P,
    (∀ l, y l ∈ Submodule.span K' (Set.range H.ex) ∧ CoeffNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G)

def SettingWithHull.HasCountableFiberComponents {m : ℕ} (T : SettingWithHull p η n n' j m) : Prop :=
  ∀ E : BigIsometricExtension k P, ∃ S : Set (K →ₐ[k] E.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E.Q,
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E.i (η h)) Q → (∀ h ∈ T.B₀, Q h = E.i (η h)) → ∃ Q' ∈ S, ∃ g : E.Q ≃ₐ[k] E.Q,
      Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (E.i (η h)) = Q' h) ∧ ∃ z : Fin m → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧
        ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)))

def UltrametricSetting.adjoinRangeClosure (T : UltrametricSetting p η n n' j) : Set P :=
  closure (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P)

structure OrthonormalFlagFrame (T : UltrametricSetting p η n n' j) where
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
  aff : ∀ y ∈ T.adjoinRangeClosure, ∃ c : MvPowerSeries (Fin M) P, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, coeff I c ∈ T.K' ∧ ‖coeff I c‖ ≤ ‖y‖) ∧
    Desingularization.NonarchimedeanAnalysis.evalTsum x c = y
  gen : True
  N : ℕ
  rel : ∀ G : MvPolynomial (Fin M) P, (∀ I, G.coeff I ∈ T.K' ∧ ‖G.coeff I‖ ≤ 1) →
    ‖MvPolynomial.eval x G‖ < 1 → ∃ (r : ℕ) (R H : Fin r → MvPolynomial (Fin M) P),
      (∀ s I, (R s).coeff I ∈ T.K' ∧ ‖(R s).coeff I‖ ≤ 1 ∧ (H s).coeff I ∈ T.K' ∧ ‖(H s).coeff I‖ ≤ 1) ∧
      (∀ s, (R s).totalDegree ≤ N ∧ ‖MvPolynomial.eval x (R s)‖ < 1) ∧
      ∀ I, ‖(G - ∑ s, H s * R s).coeff I‖ < 1
  M1 : ℕ
  h1 : Fin M1 → K
  a : Matrix (Fin M1) (Fin M) P
  a_mem : ∀ r l, a r l ∈ T.K'
  a_eq : ∀ r, η (h1 r) = ∑ l, a r l * η (h l)
  tb_mem : ∀ i, ∃ r, h1 r = T.tb i
  ss_mem : ∀ b, (∃ l, h l = T.an.ss b) ∨ ∃ r, h1 r = T.an.ss b
  Aring : Subring K
  Aring_eq : Aring = Subring.closure ((T.an.kst : Set K) ∪ Set.range h ∪ Set.range h1)
  frac : ∀ g : K, ∃ c ∈ Aring, ∃ d ∈ Aring, d ≠ 0 ∧ g = c / d
  ypb : ∃ (my : ℕ) (y : Fin my → K), (∀ i, y i ∈ Aring) ∧ ∀ g ∈ Aring, ∃! r : (Fin T.l ⊕ Fin my → Fin p) → K,
    (∀ I, r I ∈ Aring) ∧ g = ∑ I, (∏ i, (Sum.elim T.tb y) i ^ ((I i : ℕ))) * r I ^ p
  nf : ℕ
  f : Fin nf → MvPolynomial (Fin M ⊕ Fin M1) T.an.kst
  f_ker : ∀ F : MvPolynomial (Fin M ⊕ Fin M1) T.an.kst,
    MvPolynomial.eval₂ T.an.kst.subtype (Sum.elim h h1) F = 0 ↔ F ∈ Ideal.span (Set.range f)
  A00 : ∀ a : Fin M, (a : ℕ) = 0 → A a a = 1

def ContractivePointsAreHullConjugates {m : ℕ} (T : SettingWithHull p η n n' j m) : Prop :=
  ∀ (E : BigIsometricExtension k P) (Q : K →ₐ[k] E.Q) (A : Subring P), (A : Set P) = T.toUltrametricSetting.adjoinRangeClosure → ∀ (χ : A →+* E.Q),
    (∀ y, ‖χ y‖ ≤ ‖(y : P)‖) → (∀ y : A, (y : P) ∈ T.K' → χ y = E.i y) →
    (∀ (y : A) (h : K), (y : P) = η h → χ y = Q h) →
    ∃ σ : E.Q ≃ₐ[k] E.Q, IsIsometryFixing (E.i '' T.K') σ ∧ ∃ z : Fin m → E.Q, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ h : K, Q h = σ (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)))

def UltrametricSetting.OrthonormalOverUnitBall (T : UltrametricSetting p η n n' j) : Prop :=
  ∀ (r : ℕ) (y : Fin r → T.KK), (∀ s, (y s : P) ∈ T.adjoinRangeClosure ∧ ‖y s‖ ≤ 1) →
    (∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖) →
    ∀ (E : BigIsometricExtension k P) (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) → ∀ s, Desingularization.NonarchimedeanAnalysis.supNorm (c s) ≤
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (fun i => map (E.i : P →+* E.Q) (T.st i)) (c b) * map (E.i : P →+* E.Q) (T.taylor (y b)))

structure FrobeniusFiniteFrameDatum {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) where
  Fr : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst
  em : Fr.m = F.M
  ej : Fr.j = j
  P_eq : ∀ x : T.K', x ∈ Fr.P ↔ (x : P) ∈ T.P₀
  u_eq : ∀ i, Fr.u i = T.u (Fin.cast ej i)
  M_eq : ∀ a l, (Fr.M a l : P) = F.A (Fin.cast em a) (Fin.cast em l)
  Ibar_eq : Fr.ReducedIdealCharacterization
  e0_eq : Fr.e0 = T.an.e0
  e''_eq : Fr.e'' = T.an.e''
  s0_eq : ∀ i, Fr.s0 (Fin.cast e0_eq.symm i) = T.an.s0 i
  ss_eq : ∀ b, Fr.ss (Fin.cast e''_eq.symm b) = T.an.ss b
  al_eq : ∀ c, Fr.al c = T.an.al c
  M1_eq : Fr.M1 = F.M1
  a_eq : ∀ r l, (Fr.a r l : P) = F.a (Fin.cast M1_eq r) (Fin.cast em l)
  nf_eq : Fr.nf = F.nf
  f_eq : ∀ i, Fr.f i = MvPolynomial.rename (Sum.map (Fin.cast em.symm) (Fin.cast M1_eq.symm)) (F.f (Fin.cast nf_eq i))
  dg_eq : Fr.dg = F.N
  rho_eq : Fr.ρ = T.an.ρ
  nt_eq : Fr.nt = T.l
  t_idx : ∀ i, F.h1 (Fin.cast M1_eq (Fr.tIdx i)) = T.tb (Fin.cast nt_eq i)
  ss_idx : ∀ b, Sum.elim F.h F.h1 (Sum.map (Fin.cast em) (Fin.cast M1_eq) (Fr.ssIdx b)) = T.an.ss (Fin.cast e''_eq b)
  normal : ∀ c : MvPowerSeries (Fin Fr.m) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted c →
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => F.x (Fin.cast em l)) (MvPowerSeries.map T.K'.subtype c) = 0 → Fr.MemRelationIdealAtYZero c
  mt_eq : T.l + Fr.mτ = n

def FrobeniusFiniteFrameDatum.IsWound {T : UltrametricSetting p η n n' j} {F : OrthonormalFlagFrame T} (Δ : FrobeniusFiniteFrameDatum F) : Prop := Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsWound Δ.Fr.Ibar
end

end Desingularization.LogResolution.DeckTransformations
