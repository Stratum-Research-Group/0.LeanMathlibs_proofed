import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GlobalFrames
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Arc
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

def IsSmall {P : Type u} [NormedField P] [IsUltrametricDist P] (S : Set P) : Prop :=
  Cardinal.mk S < Cardinal.mk (residue P) ∧ Cardinal.aleph0 < Cardinal.mk (residue P)

structure FieldExtensionData (k P : Type u) [Field k] [NormedField P] [Algebra k P] where
  Q : Type u
  [instNumberField : NormedField Q]
  [um : IsUltrametricDist Q]
  [instAlgebra : Algebra k Q]
  big : LargeAction k Q
  i : P →ₐ[k] Q
  iso : ∀ x, ‖i x‖ = ‖x‖
attribute [instance] FieldExtensionData.instNumberField FieldExtensionData.um FieldExtensionData.instAlgebra

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

noncomputable def chartLift (hj : j ≤ n) (f : series j P) : series n P :=
  subst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) f

noncomputable def coordinateValuation (hj : j ≤ n) (f : series n P) (I : valuationVector n j →₀ ℕ) : series j P :=
  fun J => coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) f

noncomputable def fiberAt (hj : j ≤ n) (a : Fin j → P) (f : series n P) : MvPowerSeries (valuationVector n j) P :=
  fun I => evalAt a (coordinateValuation hj f I)

variable (S : ChartPredatum p ι t j) (hj : j ≤ n)

noncomputable def beta (m : Fin j) : series j P :=
  coordinateValuation hj (S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) 0

noncomputable def blockBound (a : Fin j → P) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) : ℝ :=
  supNorm (∑ s, c s • fiberAt hj a (S.Φ (h s)))

noncomputable def chartWeight {r : ℕ} (c : Fin r → series j P) (h : Fin r → S.M) : ℝ :=
  supNorm (∑ s, chartLift hj (c s) * S.Φ (h s))

def pairing (a a' : Fin j → P) : Prop :=
  IsInDomain a ∧ IsInDomain a' ∧ ∀ m, evalAt a (beta S hj m) = evalAt a' (beta S hj m)

def IsInSameBlock (a a' : Fin j → P) : Prop :=
  pairing S hj a a' ∧ ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M), blockBound S hj a c h = blockBound S hj a' c h

def IsDeckTransformation (δ : Fin j → series j P) : Prop :=
  IsAutomorphism δ ∧ (∀ m, comparison δ (beta S hj m) = beta S hj m) ∧
  ∀ (r : ℕ) (c : Fin r → series j P) (h : Fin r → S.M), (∀ s, IsBounded (c s)) →
    chartWeight S hj (fun s => comparison δ (c s)) h = chartWeight S hj c h

def FiniteDeckGroup : Prop := {δ | IsDeckTransformation S hj δ}.Finite

inductive ExtensionKind | top | inv | flat

def IsRelated : ExtensionKind → (Fin j → P) → (Fin j → P) → Prop
  | .top => fun a a' => IsInDomain a ∧ a = a'
  | .inv => IsInSameBlock S hj
  | .flat => pairing S hj

def IsBaseChange (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp ι) t j) : Prop :=
  S'.M = S.M ∧ ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map (E.i : P →+* E.Q) (S.Φ h)

structure IsTowerLevel (κ : ExtensionKind) (w β' : Fin j → series j P) : Prop where
  quot : IsQuotient p w
  tow : ∃ r, HullDynamics.IsTower p r w
  fac : ∀ m, IsBounded (β' m) ∧ beta S hj m = subst w (β' m)
  sep : ∀ a a', IsInDomain a → IsInDomain a' → ((∀ m, evalAt a (w m) = evalAt a' (w m)) ↔ IsRelated S hj κ a a')
  sepE : ∀ (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp ι) t j), IsBaseChange S E S' → ∀ a a' : Fin j → E.Q, IsInDomain a → IsInDomain a' →
    ((∀ m, evalAt a (map (E.i : P →+* E.Q) (w m)) = evalAt a' (map (E.i : P →+* E.Q) (w m))) ↔
      IsRelated S' hj κ a a')

def HasTowerLevel (κ : ExtensionKind) : Prop := ∃ w β', IsTowerLevel S hj κ w β'
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure NormalHull (η : K →ₐ[k] P) (M B₀ : IntermediateField k K) (m : ℕ) where
  ex : M →ₐ[k] series m P
  restr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h)
  const : ∀ h : M, constantCoeff (ex h) = η h
  cls : ∀ h : M, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖
  base : ∀ h : M, (h : K) ∈ B₀ → ex h = C (η h)
  coord : ∀ l, (X l : series m P) ∈ Submodule.span P (Set.range ex)
  trans : ∀ (E : FieldExtensionData k P) (z : Fin m → E.Q), (∀ l, ‖z l‖ ≤ 1) → ∃ g : E.Q ≃ₐ[k] E.Q, MemValueGroup g ∧
    (∀ h : M, g (E.i (η h)) = evalAt z (map (E.i : P →+* E.Q) (ex h))) ∧
    ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
      supNorm (∑ s, g (c s) • map (E.i : P →+* E.Q) (ex (h s))) = supNorm (∑ s, c s • map (E.i : P →+* E.Q) (ex (h s)))
  inv : ∀ (E : FieldExtensionData k P) (g : E.Q ≃ₐ[k] E.Q), IsIsoOver (Set.range fun h : M => E.i (η h)) g →
    ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
      supNorm (∑ s, g (c s) • map (E.i : P →+* E.Q) (ex (h s))) = supNorm (∑ s, c s • map (E.i : P →+* E.Q) (ex (h s)))

structure ReductionSetting [IsUltrametricDist P] (p : ℕ) (η : K →ₐ[k] P) (n n' j : ℕ) where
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
  sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K'
  closed : IsClosed (KK : Set P)
  small : IsSmall (KK : Set P)
  u : Fin j → K'
  opb : IsOrthogonalBasis p u
  ε : Fin n ⊕ Fin n' → KK
  opbK : IsOrthogonalBasis p ε
  taylorExpansion : KK →+* MvPowerSeries (Fin n ⊕ Fin n') P
  taylorExpansion_coeff : ∀ x, constantCoeff (taylorExpansion x) = x
  taylorExpansion_error : ∀ m, taylorExpansion (ε m) = C (ε m : P) + X m
  taylorExpansion_le : ∀ x I, ‖coeff I (taylorExpansion x)‖ ≤ ‖x‖
  Φ : K →ₐ[k] series n P
  vc : IsValuationCompatible p η Φ
  taylorExpansion_length : ∀ h, taylorExpansion ⟨η h, L_le h⟩ = subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') P)) (Φ h)
  st : Fin j → MvPowerSeries (Fin n ⊕ Fin n') P
  st_eq : ∀ i, st i = taylorExpansion ⟨u i, le₂ (u i).2⟩ - C ((u i : K') : P)
  st_iso : ∀ g : series j P, IsBounded g → supNorm (subst st g : MvPowerSeries (Fin n ⊕ Fin n') P) = supNorm g
  st_surj : ∀ (E : FieldExtensionData k P) (z : Fin j → E.Q), IsInDomain z → ∃ a : Fin n ⊕ Fin n' → E.Q, (∀ m, ‖a m‖ < 1) ∧
    ∀ i, evalAt a (map (E.i : P →+* E.Q) (st i)) = z i
  act : ∀ (E : FieldExtensionData k P) (g : E.Q ≃ₐ[k] E.Q), IsIsoOver (Set.range fun h => E.i (η h)) g →
    ∃ (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') E.Q) (σ : Fin j → series j E.Q),
      (∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧
      IsAutomorphism σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (taylorExpansion ⟨η h, L_le h⟩)) =
        map (E.i : P →+* E.Q) (taylorExpansion ⟨η h, L_le h⟩)) ∧
      ∀ i, subst τ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (st i)) =
        subst (fun i' => map (E.i : P →+* E.Q) (st i')) (σ i)
  grB : ∀ (h : K) (N : ℕ), h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K), (∀ s, b s ∈ B₀) ∧
    (∀ s, ‖η (b s * a s ^ p ^ N)‖ ≤ ‖η h‖) ∧ ‖η (h - ∑ s, b s * a s ^ p ^ N)‖ < ‖η h‖
  prim : ∀ x ∈ K' ⊔ η.fieldRange.toSubfield, ∀ g : Polynomial P, (∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) →
    ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 → ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ K', ‖x - c‖ < 1

variable [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

structure LiftedReductionData (p : ℕ) (η : K →ₐ[k] P) (n n' j m : ℕ) extends ReductionSetting p η n n' j where
  big : LargeAction k P
  trd : Algebra.trdeg B₀ K ≤ m
  nK : (n : Cardinal.{u}) = Algebra.trdeg k K
  ysep : ∃ y : Fin m → K, AlgebraicIndependent B₀ y ∧
    ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (Set.range y)) g
  H : NormalHull η ⊤ B₀ m
  lift : Fin n ⊕ Fin n' → series m P
  lift_int : ∀ a, IntegralityCondition (lift a) ∧ constantCoeff (lift a) = 0
  lift_L : ∀ h : K, subst lift (taylorExpansion ⟨η h, L_le h⟩) = H.ex ⟨h, trivial⟩
  lift_st : ∀ i, subst lift (st i) = (0 : series m P)
  indep : ∃ y : Fin m → series m P,
    (∀ l, y l ∈ Submodule.span K' (Set.range H.ex) ∧ IntegralityCondition (y l)) ∧
    ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ supNorm (MvPolynomial.aeval y G)

def LiftedReductionData.count {m : ℕ} (T : LiftedReductionData p η n n' j m) : Prop :=
  ∀ E : FieldExtensionData k P, ∃ S : Set (K →ₐ[k] E.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E.Q,
    IsNear (fun h => E.i (η h)) Q → (∀ h ∈ T.B₀, Q h = E.i (η h)) → ∃ Q' ∈ S, ∃ g : E.Q ≃ₐ[k] E.Q,
      MemValueGroup g ∧ (∀ h, g (E.i (η h)) = Q' h) ∧ ∃ z : Fin m → E.Q, IsInDomain z ∧
        ∀ h : K, Q h = g (evalAt z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)))

def ReductionSetting.ambientAlgebra (T : ReductionSetting p η n n' j) : Set P :=
  closure (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P)

structure OrthogonalFrame (T : ReductionSetting p η n n' j) where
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
  aff : ∀ y ∈ T.ambientAlgebra, ∃ c : MvPowerSeries (Fin M) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c ∧ (∀ I, coeff I c ∈ T.K' ∧ ‖coeff I c‖ ≤ ‖y‖) ∧
    evalAt x c = y
  gen : ∀ g : K, ∃ b : K, b ≠ 0 ∧
    η b ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (h l)) ∧
    η (g * b) ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (h l))
  N : ℕ
  rel : ∀ G : MvPolynomial (Fin M) P, (∀ I, G.coeff I ∈ T.K' ∧ ‖G.coeff I‖ ≤ 1) →
    ‖MvPolynomial.eval x G‖ < 1 → ∃ (r : ℕ) (R H : Fin r → MvPolynomial (Fin M) P),
      (∀ s I, (R s).coeff I ∈ T.K' ∧ ‖(R s).coeff I‖ ≤ 1 ∧ (H s).coeff I ∈ T.K' ∧ ‖(H s).coeff I‖ ≤ 1) ∧
      (∀ s, (R s).totalDegree ≤ N ∧ MvPolynomial.eval x (R s) = 0) ∧
      ∀ I, ‖(G - ∑ s, H s * R s).coeff I‖ < 1

def ball {m : ℕ} (T : LiftedReductionData p η n n' j m) (F : OrthogonalFrame T.toReductionSetting) : Prop :=
  ∀ (E : FieldExtensionData k P) (Q : K →ₐ[k] E.Q), (∀ h ∈ T.B₀, Q h = E.i (η h)) →
    (∀ (r : ℕ) (g : Fin r → K) (G : MvPolynomial (Fin r) P), (∀ I, G.coeff I ∈ T.K') →
      MvPolynomial.eval (fun l => η (g l)) G = 0 →
      MvPolynomial.eval₂ (E.i : P →+* E.Q) (fun l => Q (g l)) G = 0) →
    (∀ a, ‖∑ l, E.i (F.A a l) * Q (F.h l)‖ ≤ 1) →
    ∃ σ : E.Q ≃ₐ[k] E.Q, IsIsoOver (E.i '' T.K') σ ∧ ∃ z : Fin m → E.Q, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ h : K, Q h = σ (evalAt z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)))

def ReductionSetting.orthogonalComplement (T : ReductionSetting p η n n' j) : Prop :=
  ∀ (r : ℕ) (y : Fin r → T.KK), (∀ s, (y s : P) ∈ T.ambientAlgebra ∧ ‖y s‖ ≤ 1) →
    (∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖) →
    ∀ (E : FieldExtensionData k P) (c : Fin r → series j E.Q), (∀ s, IsBounded (c s)) → ∀ s, supNorm (c s) ≤
      supNorm (∑ b, subst (fun i => map (E.i : P →+* E.Q) (T.st i)) (c b) * map (E.i : P →+* E.Q) (T.taylorExpansion (y b)))

structure ReductionData {T : ReductionSetting p η n n' j} (F : OrthogonalFrame T) where
  Fr : DimensionThree.FramedDatum p T.K'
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

def ReductionData.IsWound {T : ReductionSetting p η n n' j} {F : OrthogonalFrame T} (Δ : ReductionData F) : Prop := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.IsWound (DimensionThree.reduction Δ.Fr.M Δ.Fr.I)
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
