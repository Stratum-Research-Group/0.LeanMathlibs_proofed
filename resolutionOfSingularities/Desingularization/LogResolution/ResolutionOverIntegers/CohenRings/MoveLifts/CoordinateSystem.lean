import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.ChartMixedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.RationalMixedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AdditiveGroupLaw
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationReparametrization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCommutation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusMixedPresentationCommutation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LogSubmersiveTorusPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.MonomialChartPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedCoordsRingHomExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FlattenPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DerivationOfMixedCoordsPBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TwoVariableFunctionField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SumVariableSplit
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LinearCoeffDerivation
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

namespace MixedCoordinateSystems

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalRing_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : IsLocalRing R := by
  obtain ⟨p, hp, rfl⟩ := h
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isLocalRing_of_isLocalSubalgebra (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_localizationAt hp)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, hp, rfl⟩ := h
  exact fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates C B) (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_valuationSubalgebra_dominates (O : Subalgebra k K) [IsLocalRing O] :
    ∃ V : Subalgebra k K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ Dominates V O := by
  let L : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

theorem eq_of_dominates {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R R₀ : Subalgebra k K} (hR : R ∈ W) (hR₀ : R₀ ∈ W)
    (hd : Dominates R R₀) : R = R₀ := by
  obtain ⟨s, -, -, -, hWs⟩ := hW.1
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, -, hRA⟩ := hR'
  have := isLocalRing_of_mem_spec hRA
  obtain ⟨V, hV, hVR⟩ := exists_valuationSubalgebra_dominates R
  exact hW.2 R hR R₀ hR₀ V hV hVR (dominates_trans hVR hd)

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {c x : K} (hc : c ∈ R) (hx : x ∈ spanIn R S) :
    c * x ∈ spanIn R S := by
  have h := Submodule.smul_mem (Submodule.span R S) (⟨c, hc⟩ : R) hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem mem_integralClosureIdeal_of_mem {R : Subalgebra k K} {I : Set K} {x : K} (hx : x ∈ I) : x ∈ integralClosureIdeal R I := by
  refine ⟨1, fun i => if i = 1 then -x else 0, one_pos, fun i => ?_, by simp⟩
  by_cases h : i = 1
  · subst h
    simp only [if_true, pow_one]
    exact Submodule.neg_mem _ (Submodule.subset_span hx)
  · simp only [h, if_false]
    exact Submodule.zero_mem _

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Desingularization.LogResolution.FFiniteCharPos k] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem pullback_subset_spanIn_radius_pow (D : MixedChartData F) {R : Subalgebra k K} (_hR : R ∈ F.X) :
    pullback F.X F.π R ⊆ spanIn R {D.T ^ D.r₀} := by
  intro f hf
  unfold pullback spanIn at hf
  unfold spanIn
  refine (Submodule.span_le.2 ?_) hf
  rintro g ⟨R', hR', hd, hg⟩
  obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 ((D.π_eq R' hR').2 hg)
  exact mem_spanIn_singleton_iff.2 ⟨c, hd.1 hc, rfl⟩

theorem radius_pow_boundaryExponent_mem_pullback (D : MixedChartData F) {R : Subalgebra k K} (hR : R ∈ F.X) : D.T ^ D.r₀ ∈ pullback F.X F.π R :=
  Submodule.subset_span ⟨R, hR, dominates_refl R, (D.π_eq R hR).1⟩

theorem mul_mem_pullback {R : Subalgebra k K} {c x : K} (hc : c ∈ R) (hx : x ∈ pullback F.X F.π R) :
    c * x ∈ pullback F.X F.π R :=
  mul_mem_spanIn hc hx

theorem expansion_torusCoord_eq_C {r : ℕ} {C : MixedCoordinates K r} {T : K} {p : LocalPresentation k K} (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation C T p) {Y : Fin r → K}
    (hY : C.X = Y) : ∀ x, p.τ (Y x) = MvPowerSeries.C (Y x) := by
  subst hY
  obtain ⟨-, -, -, h, -⟩ := hp
  exact h

theorem expansion_mul_radius_pow {r : ℕ} {C : MixedCoordinates K r} {T : K} {p : LocalPresentation k K} (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation C T p) (c : K) (n : ℕ) :
    p.τ (c * T ^ n) = p.τ c * MvPowerSeries.C (T ^ n) := by
  rw [map_mul, map_pow, ← hp.1, p.apply_radius, map_pow]

structure CoordinateSystem (D : MixedChartData F) where
  co : D.ι → MixedCoordinates K D.r
  sep : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis k (co i)
  etale : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart (D.A i) (co i)
  hom : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsHomogeneous F.G (co i)
  X_eq : ∀ i, (co i).X = D.X
  m_eq : ∀ i, (co i).m = D.M
  e_eq : ∀ i, (co i).e = D.E
  compat : ∀ i l, ∀ R ∈ spec (D.A i) ∩ spec (D.A l), ∀ p : LocalPresentation k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (co l) D.T p →
    ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R D.T (p.τ ((co i).θ a)) ((co i).θ a)
  aff : ∀ i (p : LocalPresentation k K), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (co i) D.T p → p.IsAdaptedToChart (D.A i)

def firstCoordinateSystem (D : MixedChartData F) : CoordinateSystem D :=
  ⟨D.CA, fun i => (D.sep i).1, fun i => (D.etale i).1, fun i => (D.hom i).1, fun i => (D.X_eq i).1,
    fun i => (D.dimN i).1, fun i => (D.dimN i).2.2.1, D.compatA, D.affA⟩

def secondCoordinateSystem (D : MixedChartData F) : CoordinateSystem D :=
  ⟨D.CB, fun i => (D.sep i).2, fun i => (D.etale i).2, fun i => (D.hom i).2, fun i => (D.X_eq i).2,
    fun i => (D.dimN i).2.1, fun i => (D.dimN i).2.2.2, D.compatB, D.affB⟩

variable {D : MixedChartData F}

noncomputable def CoordinateSystem.presentation (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsMixedPresentation k) (S : CoordinateSystem D) (i : D.ι) : LocalPresentation k K :=
  Classical.choose (hE K (S.co i) D.T (S.sep i) (by rw [S.X_eq i]; exact D.T_X))

theorem CoordinateSystem.isMixedTaylorPresentation_presentation (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsMixedPresentation k) (S : CoordinateSystem D) (i : D.ι) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (S.co i) D.T (S.presentation hE i) :=
  Classical.choose_spec (hE K (S.co i) D.T (S.sep i) (by rw [S.X_eq i]; exact D.T_X))

theorem CoordinateSystem.isAdaptedToChart_of_isMixedTaylorPresentation (S : CoordinateSystem D) (i : D.ι) {p : LocalPresentation k K} (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (S.co i) D.T p) :
    p.IsAdaptedToChart (D.A i) :=
  S.aff i p hp

noncomputable def CoordinateSystem.toPresentationFamily (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsMixedPresentation k) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationIsGroupLaw k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationsReparametrizeOfEqDims k)
    (S : CoordinateSystem D) : PresentationFamily F.X where
  ι := D.ι
  fin := D.fin
  A := D.A
  p := S.presentation hE
  chart i := ⟨(D.chart i).1, (D.chart i).2, S.isAdaptedToChart_of_isMixedTaylorPresentation i (S.isMixedTaylorPresentation_presentation hE i),
    hG K (S.co i) D.T _ (S.sep i) (S.isMixedTaylorPresentation_presentation hE i)⟩
  cover := D.cover
  compat i l R hRR := ⟨by rw [(S.isMixedTaylorPresentation_presentation hE i).1, (S.isMixedTaylorPresentation_presentation hE l).1],
    hR K (D.A i) (D.A l) (S.co i) (S.co l) D.T _ _ R (D.chart i).1 (D.chart l).1 (S.etale i) (S.etale l)
      (S.sep i) (S.sep l) (D.T_mem i) (D.T_mem l) D.T_ne hRR.1 hRR.2 (S.isMixedTaylorPresentation_presentation hE i) (S.isMixedTaylorPresentation_presentation hE l)
      (by rw [S.m_eq, S.m_eq]) (by rw [S.e_eq, S.e_eq])
      (fun x => by rw [S.X_eq i]; exact expansion_torusCoord_eq_C (S.isMixedTaylorPresentation_presentation hE l) (S.X_eq l) x)
      (S.compat i l R hRR _ (S.isMixedTaylorPresentation_presentation hE l))⟩

section
variable (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsMixedPresentation k) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationIsGroupLaw k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationsReparametrizeOfEqDims k) (S : CoordinateSystem D)

theorem CoordinateSystem.exists_eq_presentation_of_mem_presentationsAt {R : Subalgebra k K} (hRX : R ∈ F.X) {q : LocalPresentation k K} (hq : q ∈ (S.toPresentationFamily hE hG hR).presentationsAt R) :
    ∃ i, q = S.presentation hE i ∧ R ∈ spec (D.A i) := by
  obtain ⟨i, rfl, R₀, h0, hd⟩ := hq
  refine ⟨i, rfl, ?_⟩
  have h := eq_of_dominates F.var hRX ((D.chart i).2 h0) hd
  rw [h]
  exact h0

theorem CoordinateSystem.stabilizesIdeal_pullback (hEq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationHasCoeffsInChart k) : (S.toPresentationFamily hE hG hR).StabilizesIdeal F.X (pullback F.X F.π) := by
  intro R hRX q hq f hf
  obtain ⟨i, rfl, hRi⟩ := S.exists_eq_presentation_of_mem_presentationsAt hE hG hR hRX hq
  have hsp := S.isMixedTaylorPresentation_presentation hE i
  have hER := (hEq K (D.A i) (S.co i) D.T _ (D.chart i).1 (S.etale i) (S.sep i) (D.T_mem i) hsp).2 R hRi
  obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 (pullback_subset_spanIn_radius_pow D hRX hf)
  intro d
  rw [expansion_mul_radius_pow hsp, coeff_mul_C]
  exact mem_integralClosureIdeal_of_mem (mul_mem_pullback (hER c hc d) (radius_pow_boundaryExponent_mem_pullback D hRX))

theorem CoordinateSystem.radius_eq_zero_or_mem_monomials (i : D.ι) : ((S.toPresentationFamily hE hG hR).p i).T = 0 ∨
    ∀ R ∈ spec ((S.toPresentationFamily hE hG hR).A i), ((S.toPresentationFamily hE hG hR).p i).T ∈ monomials (pullback F.X F.π) R := by
  right
  intro R hR
  have hT : (S.presentation hE i).T = D.T := (S.isMixedTaylorPresentation_presentation hE i).1
  change (S.presentation hE i).T ∈ monomials (pullback F.X F.π) R
  rw [hT]
  change R ∈ spec (D.A i) at hR
  have hRX : R ∈ F.X := (D.chart i).2 hR
  have hTR : D.T ∈ R := le_of_mem_spec hR (D.T_mem i)
  refine ⟨hTR, D.T_ne, fun f hf => ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 (pullback_subset_spanIn_radius_pow D hRX hf)
  refine ⟨R.mul_mem hc (R.pow_mem hTR _), 1, ?_⟩
  rw [pow_one]
  refine mem_spanIn_singleton_iff.2 ⟨c * D.T ^ (D.r₀ - 1), R.mul_mem hc (R.pow_mem hTR _), ?_⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel D.r₀_pos]

theorem CoordinateSystem.presentationsCommute_torusPres (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusCommutesWithMixedPresentation k) : ∀ R ∈ F.X, ∀ q ∈ (S.toPresentationFamily hE hG hR).presentationsAt R, PresentationsCommute R D.tor q := by
  intro R hRX q hq
  obtain ⟨i, rfl, hRi⟩ := S.exists_eq_presentation_of_mem_presentationsAt hE hG hR hRX hq
  exact hT K F.G D.tor (D.A i) (S.co i) D.T _ R D.isTor (D.chart i).1 (S.etale i) (S.sep i) (D.T_mem i)
    D.T_ne hRi (S.hom i) D.T_hom (S.isMixedTaylorPresentation_presentation hE i)

end
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Desingularization.LogResolution.FFiniteCharPos k] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {D : MixedChartData F}

theorem one_mem_boundaryIdeal_of_isUnitIn_radius {i : D.ι} {R : Subalgebra k K} (hRi : R ∈ spec (D.A i)) (hu : IsUnitIn R D.T) :
    (1 : K) ∈ F.π R := by
  obtain ⟨G0, -, -, -, hG0⟩ := F.idl (D.A i) (D.chart i).1 (D.chart i).2
  have h1 := (D.π_eq R ((D.chart i).2 hRi)).1
  rw [hG0 R hRi] at h1 ⊢
  have := mul_mem_spanIn (R.pow_mem hu.2.2 D.r₀) h1
  rwa [← mul_pow, inv_mul_cancel₀ hu.2.1, one_pow] at this

theorem CoordinateSystem.isLogSubmersive_of_isUnitIn_radius (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsMixedPresentation k) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationIsGroupLaw k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationsReparametrizeOfEqDims k) (S : CoordinateSystem D)
    (hUn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusMixedPresentationLogSubmersive k) : ∀ R ∈ F.X, ∀ q ∈ (S.toPresentationFamily hE hG hR).presentationsAt R, IsUnitIn R q.T →
      IsLogSubmersive (pullback F.X F.π) R (wordExpansion [D.tor, q]) := by
  intro R hRX q hq hu
  obtain ⟨i, rfl, hRi⟩ := S.exists_eq_presentation_of_mem_presentationsAt hE hG hR hRX hq
  have hsp := S.isMixedTaylorPresentation_presentation hE i
  have huT : IsUnitIn R D.T := hsp.1 ▸ hu
  have hwt := D.X_wt
  rw [← S.X_eq i] at hwt
  exact hUn K F D.tor (D.A i) (S.co i) D.T _ R D.isTor (D.chart i).1 (S.etale i) (S.sep i) (D.T_mem i) hRi
    hRX (S.hom i) D.T_hom hwt hsp huT (fun x => by rw [S.X_eq i]; exact D.X_unit R hRX huT x)
    (one_mem_boundaryIdeal_of_isUnitIn_radius hRi huT)

theorem CoordinateSystem.isRationalAt_of_isUnitIn_radius (hE : ExistsMixedPresentation k) (hG : MixedPresentationIsGroupLaw k) (hR : MixedPresentationsReparametrizeOfEqDims k) (S : CoordinateSystem D) :
    ∀ R ∈ F.X, ∀ q ∈ (S.toPresentationFamily hE hG hR).presentationsAt R, IsUnitIn R q.T → IsRationalAt (pullback F.X F.π) R q.τ := by
  intro R hRX q hq hu
  obtain ⟨i, rfl, hRi⟩ := S.exists_eq_presentation_of_mem_presentationsAt hE hG hR hRX hq
  have hsp := S.isMixedTaylorPresentation_presentation hE i
  exact TiltFrameReduction.rationalOfMixedCoordinates k K F _ (D.A i) R _ D.T (D.chart i).1 (S.etale i) (D.T_mem i) hsp hRi hRX
    (one_mem_boundaryIdeal_of_isUnitIn_radius hRi (hsp.1 ▸ hu))

theorem presentationsCommute_first_second_coordinateSystems (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsMixedPresentation k) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationIsGroupLaw k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationsReparametrizeOfEqDims k) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationsCommute k) :
    ∀ R ∈ F.X, ∀ p ∈ ((firstCoordinateSystem D).toPresentationFamily hE hG hR).presentationsAt R, ∀ q ∈ ((secondCoordinateSystem D).toPresentationFamily hE hG hR).presentationsAt R, PresentationsCommute R p q := by
  intro R hRX p hp q hq
  obtain ⟨i, rfl, hRi⟩ := (firstCoordinateSystem D).exists_eq_presentation_of_mem_presentationsAt hE hG hR hRX hp
  obtain ⟨l, rfl, hRl⟩ := (secondCoordinateSystem D).exists_eq_presentation_of_mem_presentationsAt hE hG hR hRX hq
  have hpi := (firstCoordinateSystem D).isMixedTaylorPresentation_presentation hE i
  have hql := (secondCoordinateSystem D).isMixedTaylorPresentation_presentation hE l
  exact hC K (D.A i) (D.A l) (D.CA i) (D.CB l) D.T _ _ R (D.chart i).1 (D.chart l).1 (D.etale i).1
    (D.etale l).2 (D.sep i).1 (D.sep l).2 (D.T_mem i) (D.T_mem l) D.T_ne hRi hRl hpi hql
    (fun x => by rw [(D.X_eq l).2]; exact expansion_torusCoord_eq_C hpi (D.X_eq i).1 x)
    (D.desc i l R ⟨hRi, hRl⟩ _ _ hpi hql)

end

end MixedCoordinateSystems

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordinateSystems in
theorem existsMixedPresentationChain_of_existsMixedPresentation (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (_hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.RingHomToPowerSeriesUniqueOnPBasis k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsMixedPresentation k) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationIsGroupLaw k)
    (hEq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationHasCoeffsInChart k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationsReparametrizeOfEqDims k) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedPresentationsCommute k) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusCommutesWithMixedPresentation k)
    (hUn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusMixedPresentationLogSubmersive k) : ExistsMixedPresentationChain k := by
  intro K _ _ j F D
  refine ⟨(firstCoordinateSystem D).toPresentationFamily hE hG hR, (secondCoordinateSystem D).toPresentationFamily hE hG hR,
    { tor := D.tor, isTor := D.isTor, M := [(firstCoordinateSystem D).toPresentationFamily hE hG hR, (secondCoordinateSystem D).toPresentationFamily hE hG hR], πst := ?_, rad := ?_,
      commT := ?_, blk := 0, comm := ?_, unit := ?_, rat := ?_ },
    rfl, rfl, ?_, ?_⟩
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (firstCoordinateSystem D).stabilizesIdeal_pullback hE hG hR hEq
    · exact (secondCoordinateSystem D).stabilizesIdeal_pullback hE hG hR hEq
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (firstCoordinateSystem D).radius_eq_zero_or_mem_monomials hE hG hR
    · exact (secondCoordinateSystem D).radius_eq_zero_or_mem_monomials hE hG hR
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (firstCoordinateSystem D).presentationsCommute_torusPres hE hG hR hT
    · exact (secondCoordinateSystem D).presentationsCommute_torusPres hE hG hR hT
  · exact List.pairwise_pair.2 (presentationsCommute_first_second_coordinateSystems hE hG hR hC)
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (firstCoordinateSystem D).isLogSubmersive_of_isUnitIn_radius hE hG hR hUn
    · exact (secondCoordinateSystem D).isLogSubmersive_of_isUnitIn_radius hE hG hR hUn
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (firstCoordinateSystem D).isRationalAt_of_isUnitIn_radius hE hG hR
    · exact (secondCoordinateSystem D).isRationalAt_of_isUnitIn_radius hE hG hR
  · intro R p hp
    obtain ⟨i, rfl, h⟩ := hp
    exact ⟨i, h, (firstCoordinateSystem D).isMixedTaylorPresentation_presentation hE i⟩
  · intro R p hp
    obtain ⟨i, rfl, h⟩ := hp
    exact ⟨i, h, (secondCoordinateSystem D).isMixedTaylorPresentation_presentation hE i⟩

theorem existsMixedPresentationChain (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : ExistsMixedPresentationChain k :=
  existsMixedPresentationChain_of_existsMixedPresentation k (ringHomToPowerSeriesUniqueOnPBasis k) (existsMixedPresentation k) (mixedPresentationIsGroupLaw_of_uniqueOnPBasis k (ringHomToPowerSeriesUniqueOnPBasis k)) (mixedPresentationHasCoeffsInChart k)
    (mixedPresentationsReparametrizeOfEqDims_of_uniqueOnPBasis k (ringHomToPowerSeriesUniqueOnPBasis k) (mixedPresentationHasCoeffsInChart k)) (mixedPresentationsCommute_of_uniqueOnPBasis k (ringHomToPowerSeriesUniqueOnPBasis k) (mixedPresentationHasCoeffsInChart k))
    (torusCommutesWithMixedPresentation_of_uniqueOnPBasis k (ringHomToPowerSeriesUniqueOnPBasis k) (mixedPresentationHasCoeffsInChart k)) (torusMixedPresentationLogSubmersive_of_hasCoeffsInChart k (ringHomToPowerSeriesUniqueOnPBasis k) (mixedPresentationHasCoeffsInChart k))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
