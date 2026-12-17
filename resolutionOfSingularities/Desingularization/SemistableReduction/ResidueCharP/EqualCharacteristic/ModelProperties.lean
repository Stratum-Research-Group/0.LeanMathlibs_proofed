import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure IntegralClosureProperties (K : Type u) [Field K] [Algebra k K] : Prop where
  val : ∀ {R : Subalgebra vk.integer K} {I : Set K} {f : K},
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → R ≤ O → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I
  val_dom : ∀ {R : Subalgebra vk.integer K} {I : Set K} {f : K}, IsLocalSubalgebra R →
    (f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → Dominates O R → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I)
  span : ∀ {R : Subalgebra vk.integer K} {I : Set K},
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I
  mono : ∀ {R R' : Subalgebra vk.integer K} {I I' : Set K}, R ≤ R' → I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' I' →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' I'
  mul : ∀ {R : Subalgebra vk.integer K} {I J : Set K} {f g : K}, f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I → g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R J →
    f * g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K)
  pow : ∀ {R : Subalgebra vk.integer K} {I : Set K} {f : K} {n : ℕ}, 0 < n →
    (f ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((Submodule.span R I ^ n : Submodule R K) : Set K) ↔ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I)
  princ : ∀ {R : Subalgebra vk.integer K} {g : K}, IsNormal R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {g} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}
  sub : ∀ {R : Subalgebra vk.integer K} {I : Set K}, IsNormal R → I ⊆ R →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ⊆ radical R I
  loc : ∀ {A R : Subalgebra vk.integer K} {I : Set K}, IsLocalizationOf A R →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A I)
  idl : ∀ {W : ModelSpace vk K} {J : IdealSheaf vk K}, IsCoherentIdealSheaf W J → IsCoherentIdealSheaf W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J)
  norm : ∀ {R : Subalgebra vk.integer K} {I : Set K} {f : K} {w : SeminormPoint vk K} {t : ℝ},
    w.HasCenter R → I ⊆ w.R → f ∈ w.R → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I → 0 ≤ t → (∀ g ∈ I, w.v g ≤ t) → w.v f ≤ t

def IntegralClosureGradingInvariant (K : Type u) [Field K] [Algebra k K] : Prop := ∀ {j} {G : TorusGrading vk K j} {W : ModelSpace vk K} {J : IdealSheaf vk K},
  IsCoherentIdealSheaf W J → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J)

structure ValuativeCriteria (K : Type u) [Field K] [Algebra k K] : Prop where
  dvr : ∀ {R : Subalgebra vk.integer K}, IsPoint R → R ≠ ⊤ →
    ∃ O, IsValuationSubalgebra O ∧ IsRankOneValuation O ∧ Dominates O R
  ofDvr : ∀ {O : Subalgebra vk.integer K}, IsValuationSubalgebra O → IsRankOneValuation O →
    ∃ w : SeminormPoint vk K, w.R = ⊤ ∧ w.HasCenter O ∧ ∀ x, x ∈ O ↔ w.v x ≤ 1
  ex : ∀ {R : Subalgebra vk.integer K}, IsPoint R → ∃ w : SeminormPoint vk K, w.R = ⊤ ∧ w.HasCenter R
  test : ∀ {R : Subalgebra vk.integer K} {T : Set K} {f : K}, IsPoint R → T.Finite →
    (∃ g ∈ T, g ≠ 0) → (f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T ↔ ∀ w : SeminormPoint vk K, w.R = ⊤ → w.HasCenter R → ∃ g ∈ T, w.v f ≤ w.v g)
  mem : ∀ {R : Subalgebra vk.integer K} {f : K}, IsPoint R →
    (f ∈ R ↔ ∀ w : SeminormPoint vk K, w.R = ⊤ → w.HasCenter R → w.v f ≤ 1)

structure NormalizedBlowupCharts (K : Type u) [Field K] [Algebra k K] : Prop where
  blc_chart : ∀ {A : Subalgebra vk.integer K} {S : Set K} {s}, IsAffineChart A → S.Finite →
    IsAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j} (G : TorusGrading vk K j), G.IsHomogeneousSubalgebra A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsHomogeneousSubalgebra (normalizedBlowupChart A S s)
  charts : ∀ {W : ModelSpace vk K} {J : IdealSheaf vk K} {A S R'}, IsSeparatedVariety W → spec A ⊆ W →
    IsGeneratedOn A J S → ((R' ∈ normalizedBlowup W J ∧ A ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart A S s))
  at_pt : ∀ {W : ModelSpace vk K} {J : IdealSheaf vk K} {R R'} {S : Set K}, IsSeparatedVariety W → IsCoherentIdealSheaf W J →
    R ∈ W → J R = span R S → ((R' ∈ normalizedBlowup W J ∧ R ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart R S s))
  var : ∀ {W : ModelSpace vk K} {J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W J →
    IsSeparatedVariety (normalizedBlowup W J) ∧ IsModification (normalizedBlowup W J) W ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts (normalizedBlowup W J)
  up : ∀ {W : ModelSpace vk K} {J : IdealSheaf vk K} {R S}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → R ∈ W →
    IsLocalSubalgebra S → IsNormal S → Dominates S R → (∃ g, span S (J R) = span S {g}) → ∃ R' ∈ normalizedBlowup W J, Dominates S R'
  of_princ : ∀ {W : ModelSpace vk K} {J : IdealSheaf vk K} {R}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → R ∈ W →
    (R ∈ normalizedBlowup W J ↔ IsPrincipalAt J R)
  res : ∀ {V W : ModelSpace vk K} {J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → IsOpenSubspace V W →
    normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} ∧ IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup W J)
  congr : ∀ {W : ModelSpace vk K} {I J : IdealSheaf vk K}, (∀ R ∈ W, I R = J R) → normalizedBlowup W I = normalizedBlowup W J

structure NormalizedBlowupIdentities (K : Type u) [Field K] [Algebra k K] : Prop where
  eq_of : ∀ {W : ModelSpace vk K} {I J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R) → (∀ R ∈ normalizedBlowup W I, IsPrincipalAt (pullback W J) R) → normalizedBlowup W I = normalizedBlowup W J
  over_iff : ∀ {W W' : ModelSpace vk K} {I : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I →
    (∀ R ∈ W', IsPoint R) → IsOver W' W → ((∀ R ∈ W', IsPrincipalAt (pullback W I) R) ↔ IsOver W' (normalizedBlowup W I))
  mul : ∀ {W : ModelSpace vk K} {I J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    normalizedBlowup W (idealMul I J) = normalizedBlowup (normalizedBlowup W I) (pullback W J) ∧ normalizedBlowup W (idealMul I J) = normalizedBlowup W (idealMul J I)
  icl : ∀ {W : ModelSpace vk K} {I J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    (∀ R ∈ W, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R)) → normalizedBlowup W I = normalizedBlowup W J
  pow : ∀ {W : ModelSpace vk K} {I : IdealSheaf vk K} {n : ℕ}, IsSeparatedVariety W → IsCoherentIdealSheaf W I → 0 < n →
    normalizedBlowup W (idealPow I n) = normalizedBlowup W I
  modif_trans : ∀ {W W' W'' : ModelSpace vk K}, IsSeparatedVariety W → IsSeparatedVariety W' →
    IsModification W' W → IsModification W'' W' → IsModification W'' W
  icl_test : ∀ {W W' : ModelSpace vk K} {R} {I : Set K} {f : K}, IsSeparatedVariety W → IsModification W' W →
    (∀ R' ∈ W', IsLocalSubalgebra R') → R ∈ W → (f ∈ GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ R' ∈ W', Dominates R' R → f ∈ GlobalPrincipalization.integralClosureIdeal R' I)
  surj : ∀ {W W' : ModelSpace vk K} {R}, IsSeparatedVariety W → IsModification W' W → (∀ R' ∈ W', IsLocalSubalgebra R') →
    R ∈ W → ∃ R' ∈ W', Dominates R' R
  isVariety : Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup.NormalizedBlowupIsVariety vk K

def IteratedBlowupEqBlowup (K : Type u) [Field K] [Algebra k K] : Prop := ∀ {X : ModelSpace vk K} {J J' : IdealSheaf vk K}, IsSeparatedVariety X → IsCoherentIdealSheaf X J →
  IsCoherentIdealSheaf (normalizedBlowup X J) J' → ∃ d₀ : ℕ, ∀ d ≥ d₀,
    (∀ R ∈ normalizedBlowup X J, pullback X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) R = idealMul (idealPow (pullback X J) d) J' R) ∧
    normalizedBlowup X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) = normalizedBlowup (normalizedBlowup X J) J'

structure RealPointProperties (K : Type u) [Field K] [Algebra k K] : Prop where
  loc : ∀ (w : SeminormPoint vk K), IsLocalSubalgebra w.R
  cen_loc : ∀ {w : SeminormPoint vk K} {R}, w.HasCenter R → IsLocalSubalgebra R
  cen_ex : ∀ {w : SeminormPoint vk K} {A : Subalgebra vk.integer K}, A ≤ w.R → (∀ f ∈ A, w.v f ≤ 1) →
    ∃ R ∈ spec A, w.HasCenter R
  cen_val : ∀ (w : SeminormPoint vk K), ∃ O, IsValuationSubalgebra O ∧ ∀ R, w.HasCenter R → Dominates O R
  cen_uniq : ∀ {W : ModelSpace vk K} {w : SeminormPoint vk K} {R R'}, IsSeparatedVariety W → R ∈ W → R' ∈ W →
    w.HasCenter R → w.HasCenter R' → R = R'
  norm : ∀ {W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} {R} {T : Set K}, IsSeparatedVariety W →
    R ∈ W → w.HasCenter R → T.Finite → T.Nonempty → T ⊆ R → J R = span R T →
    (∃ g ∈ T, idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm W J w
  norm_ops : ∀ {W : ModelSpace vk K} {I J : IdealSheaf vk K} {w : SeminormPoint vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I →
    IsCoherentIdealSheaf W J → (∃ R ∈ W, w.HasCenter R) → idealNorm W (idealMul I J) w = idealNorm W I w * idealNorm W J w ∧
    idealNorm W (idealAdd I J) w = max (idealNorm W I w) (idealNorm W J w) ∧ (∀ n, idealNorm W (idealPow I n) w = idealNorm W I w ^ n) ∧
    idealNorm W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I) w = idealNorm W I w ∧ 0 ≤ idealNorm W I w ∧ idealNorm W I w ≤ 1 ∧
    ∀ R ∈ W, w.HasCenter R → (idealNorm W I w = 1 ↔ (1 : K) ∈ I R)
  norm_pull : ∀ {W W' : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K}, IsSeparatedVariety W →
    IsSeparatedVariety W' → IsOver W' W → IsCoherentIdealSheaf W J → (∃ R ∈ W', w.HasCenter R) → idealNorm W' (pullback W J) w = idealNorm W J w
  norm_res : ∀ {V W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K}, IsSeparatedVariety W → V ⊆ W →
    (∃ R ∈ V, w.HasCenter R) → idealNorm V J w = idealNorm W J w
  pow : ∀ (w : SeminormPoint vk K) (t : ℝ), (∀ c : k, c ≠ 0 → w.v (algebraMap k K c) = 1) →
    0 < t → ∃ w', IsRpow w w' t ∧
    (∀ R, w'.HasCenter R ↔ w.HasCenter R) ∧ ∀ W J, IsSeparatedVariety W → IsCoherentIdealSheaf W J → idealNorm W J w' = idealNorm W J w ^ t
  ext : ∀ {w w' : SeminormPoint vk K} {A : Subalgebra vk.integer K}, w.R ∈ spec A → w'.R ∈ spec A →
    (∀ f ∈ A, w.v f = w'.v f) → w = w'

structure ModelProperties (K : Type u) [Field K] [Algebra k K] : Prop where
  var : ∀ {j} {F : EquivariantVarietyWithBoundary vk K j} {W}, F.IsAdmissibleBlowup W → IsSeparatedVariety W ∧ F.G.IsCoveredByHomogeneousCharts W ∧
    IsModification W F.X ∧ F.IsAdmissibleIdeal W (pullback F.X F.π) ∧ F.tube W = F.tube F.X ∧
    ∀ R, (R ∈ W ∧ (1 : K) ∈ pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R)
  self : ∀ {j} (F : EquivariantVarietyWithBoundary vk K j), F.IsAdmissibleBlowup F.X ∧ F.IsAdmissibleIdeal F.X F.π
  isModel_blowup : ∀ {j} {F : EquivariantVarietyWithBoundary vk K j} {W J}, F.IsAdmissibleBlowup W → F.IsAdmissibleIdeal W J → F.IsAdmissibleBlowup (normalizedBlowup W J)
  centre : ∀ {j} {F : EquivariantVarietyWithBoundary vk K j} {W w}, F.IsAdmissibleBlowup W → w ∈ F.tube F.X →
    ∃! R, R ∈ W ∧ w.HasCenter R
  surj : ∀ {j} {F : EquivariantVarietyWithBoundary vk K j} {W R}, F.IsAdmissibleBlowup W → R ∈ W →
    (∃ w ∈ F.tube F.X, w.R = ⊤ ∧ w.HasCenter R) ∧ ((1 : K) ∉ pullback F.X F.π R → ∃ w ∈ F.normalizedTube, w.R = ⊤ ∧ w.HasCenter R)
  pos : ∀ {j} {F : EquivariantVarietyWithBoundary vk K j} {W V J w}, F.IsAdmissibleBlowup W → IsOpenSubspace V W → IsCoherentIdealSheaf V J →
    IsCosupportedIn V J (pullback F.X F.π) → w ∈ F.tube V → 0 < idealNorm V J w
  qops : ∀ {j} {F : EquivariantVarietyWithBoundary vk K j} {W V I J}, F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.IsAdmissibleIdeal V I →
    F.IsAdmissibleIdeal V J → F.IsAdmissibleIdeal V (idealMul I J) ∧ F.IsAdmissibleIdeal V (idealAdd I J) ∧ (∀ n, F.IsAdmissibleIdeal V (idealPow I n)) ∧ F.IsAdmissibleIdeal V (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I)
  join : ∀ {j} {F : EquivariantVarietyWithBoundary vk K j} {W W'}, F.IsAdmissibleBlowup W → F.IsAdmissibleBlowup W' →
    ∃ W'', F.IsAdmissibleBlowup W'' ∧ IsModification W'' W ∧ IsModification W'' W'
  pullbackIdealQuasiCoherent : Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace.PullbackIdealQuasiCoherent vk K
  piPow : Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace.PowUniformizerLeIdeal vk K
  closeUp : Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup.IdealExtendsByClosure vk K
  iterated_blowup : Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup.BlowupOfBlowupIsBlowup vk K

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
