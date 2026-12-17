import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.DegreeZeroIntegrality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.EffectiveCartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.FiberWeightZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GradingOnNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NonZeroDivisorGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightedRoots
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightZeroFactorization
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.presheaf_map_surjective_of_eq {Y : Scheme.{u}} {A B : Y.Opens} (h : A ≤ B) (e : A = B) :
    Function.Surjective (Y.presheaf.map (homOfLE h).op).hom := by
  subst e
  intro x
  refine ⟨x, ?_⟩
  rw [show (homOfLE h : A ⟶ A) = 𝟙 A from rfl, op_id, CategoryTheory.Functor.map_id]
  rfl

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_mem_weight_zero_of_factorization (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) {qb : X.FS ⟶ X.D.Fb}
    (hqb : qb ≫ X.D.πb ≫ E.I.subschemeι = X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q)
    {U : E.EE.affineOpens} {P : X.D.Nu.affineOpens} {hP : P.1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1} {h : Γ(X.D.Nu, P.1)} {d : ℤ}
    {f : Γ(E.EE, U.1)} (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IsWeightedRoot X δ U P hP h d f) (he : qb ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h)
    (t : Γ(X.D.Fb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f)) :
    qb.appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) he.ge t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) 0 := by
  obtain ⟨hYa, hYm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove_mem_charts hJ hX hQ
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.pullbackGradingCompatible_of_centerIdealHomogeneous hJ Tr κ δ E X hX
  obtain ⟨hi, hgm⟩ := hG.1.2.2.1 _ hYm
  letI : GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal _ hi hgm
  have hFSn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X.FS := by
    obtain ⟨-, -, -, -, -, -, hN, -⟩ := hX.2.2.2.2
    exact hN
  haveI : IsReduced X.FS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hFSn
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.quotientMap_comp_eq hqb
  have hYU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) ⁻¹ᵁ U.1 := fun y hy => by
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).base y ∈ P.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_le_preimage _ _ _ _ hy
    rw [hP] at h1
    exact h1
  have hf'0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_mem_fiberWeight_zero hJ hX hQ hYU f
  have hf'nz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU f ∈ nonZeroDivisors Γ(X.FS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_eq_pow_mul_weightUnit hQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_le_preimage _ _ _ _) hYU]
    exact mul_mem_nonZeroDivisors.mpr ⟨pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_generator_mem_nonZeroDivisors hX P h) _, ((Units.isUnit _).map _).mem_nonZeroDivisors⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hπb⟩ := hX.2.2.1.1
  have hfJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_closureIdeal_of_isWeightedRoot hX hQ
  have hπb' := hπb
  obtain ⟨B, b, νb, hb, hνb, hfin, -⟩ := hπb'
  haveI := hfin
  have hLb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup hπb
  have hpb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X = νb ≫ (b ≫ E.I.subschemeι) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient, ← hνb, Category.assoc]
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.weightZeroIdeal δ).comap (b ≫ E.I.subschemeι)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact hb.1
  have hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.weightZeroIdeal δ).comap (νb ≫ b ≫ E.I.subschemeι)) := by
    rw [← hpb]; exact hLb
  let US : E.I.subscheme.affineOpens := ⟨E.I.subschemeι ⁻¹ᵁ U.1, U.2.preimage _⟩
  obtain ⟨DB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.nonempty_blowupAffineCharts hb US
  have ha : E.I.subschemeι.app U.1 f ∈ ((X.D.weightZeroIdeal δ).comap E.I.subschemeι).ideal US := by
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ U US le_rfl, Scheme.Hom.app_eq_appLE]
    exact Ideal.mem_map_of_mem _ hfJ
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f = νb ⁻¹ᵁ DB.Bc (E.I.subschemeι.app U.1 f) := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X) (X.D.weightZeroIdeal δ) U.1 f = _
    rw [hpb, le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_comp_le_preimage νb _ _ U f hfJ hB hY) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_generatorLocus_le_comp νb _ _ U.1 f), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_comp]
    erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_eq_blowupChart DB ha]
  have eψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h ≤ (qb ≫ νb) ⁻¹ᵁ DB.Bc (E.I.subschemeι.app U.1 f) := fun y hy => by
    have h1 : y ∈ qb ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f := by rw [he]; exact hy
    have h2 : qb.base y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f := h1
    rw [heq] at h2
    exact h2
  set a := E.I.subschemeι.app U.1 f with ha_def
  have c1 : (qb ≫ νb) ≫ b = qb ≫ X.D.πb := by rw [Category.assoc, hνb]
  have c2 : (qb ≫ X.D.πb) ≫ E.I.subschemeι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D := by rw [Category.assoc]; exact hm
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h ≤ ((qb ≫ νb) ≫ b) ⁻¹ᵁ US.1 := fun y hy => DB.le a (eψ hy)
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h ≤ (qb ≫ X.D.πb) ⁻¹ᵁ US.1 := c1 ▸ e1
  have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h ≤ ((qb ≫ X.D.πb) ≫ E.I.subschemeι) ⁻¹ᵁ U.1 := c2.symm ▸ hYU
  have hψE : ∀ g : Γ(E.EE, U.1), (qb ≫ νb).appLE (DB.Bc a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) eψ
      (b.appLE US.1 (DB.Bc a) (DB.le a) (E.I.subschemeι.app U.1 g)) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU g := by
    intro g
    calc _ = ((qb ≫ νb) ≫ b).appLE US.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) e1 (E.I.subschemeι.app U.1 g) :=
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp _ _ _ _ _ _
      _ = (qb ≫ X.D.πb).appLE US.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) e2 (E.I.subschemeι.app U.1 g) :=
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_congr c1 _ _ _ _ _
      _ = (qb ≫ X.D.πb).appLE US.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) e2 (E.I.subschemeι.appLE U.1 US.1 le_rfl g) := by
          rw [Scheme.Hom.app_eq_appLE]
      _ = ((qb ≫ X.D.πb) ≫ E.I.subschemeι).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) e3 g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp _ _ _ _ _ _
      _ = _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_congr c2 _ _ _ _ _
  have hψ0 : ∀ y : Γ(B, DB.Bc a),
      (qb ≫ νb).appLE (DB.Bc a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) eψ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) 0 := by
    intro y
    obtain ⟨n, r, -, hy⟩ := DB.sub a ha y
    obtain ⟨rE, hrE⟩ := E.I.subschemeι.app_surjective U.1 U.2 r
    have h1 := congrArg ((qb ≫ νb).appLE (DB.Bc a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) eψ) hy
    have h2 := hψE f
    rw [← ha_def] at h2
    rw [map_mul, map_pow, ← hrE, h2, hψE rE] at h1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_degree_zero_of_pow_mul_eq _ hf'0 hf'nz (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_mem_fiberWeight_zero hJ hX hQ hYU rE) n h1
  have hρ : (νb.appLE (DB.Bc a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f) heq.le).hom.IsIntegral := by
    have hfinB := νb.finite_app (DB.Bc a) (DB.aff a ha)
    have hsurj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.presheaf_map_surjective_of_eq (Y := X.D.Fb) heq.le heq
    exact RingHom.IsIntegral.trans _ _ hfinB.to_isIntegral (RingHom.isIntegral_of_surjective _ hsurj)
  obtain ⟨Q, hQm, hQt⟩ := hρ t
  letI : Algebra Γ(B, DB.Bc a) Γ(X.FS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) :=
    ((qb ≫ νb).appLE (DB.Bc a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) eψ).hom.toAlgebra
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.mem_degree_zero_of_isIntegral _ hψ0 ⟨Q, hQm, ?_⟩
  have hcomp : νb.appLE (DB.Bc a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f) heq.le ≫ qb.appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) he.ge =
      (qb ≫ νb).appLE (DB.Bc a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) eψ := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  show Q.eval₂ ((qb ≫ νb).appLE (DB.Bc a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) eψ).hom _ = 0
  rw [← hcomp, CommRingCat.hom_comp, ← Polynomial.hom_eval₂, hQt, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightZeroFactorization
