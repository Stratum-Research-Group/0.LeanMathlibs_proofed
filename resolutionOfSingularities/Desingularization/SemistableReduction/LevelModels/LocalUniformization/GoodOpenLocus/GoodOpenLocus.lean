import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpennessOfSemistableLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwaySubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UniformizerPowerMultiples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.GoodOpenLocus
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.OpennessOfGoodLocus Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isU_or_isU_of_isU_add (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (hR : R ∈ spec A) (a b : A)
    (h : IsUnitIn R ((a + b : A) : K)) : IsUnitIn R (a : K) ∨ IsUnitIn R (b : K) := by
  obtain ⟨p, -, hmem, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
  by_contra hc
  push_neg at hc
  exact (hmem (a + b)).1 (p.add_mem ((hmem a).2 hc.1) ((hmem b).2 hc.2)) h

theorem isU_of_isU_mul (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (hR : R ∈ spec A) (c a : A)
    (h : IsUnitIn R ((c * a : A) : K)) : IsUnitIn R (a : K) := by
  obtain ⟨p, -, hmem, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
  by_contra hc
  exact (hmem (c * a)).1 (p.mul_mem_left c ((hmem a).2 hc)) h

theorem isU_pow {R : Subalgebra vk.integer K} {x : K} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem h.1 n, pow_ne_zero n h.2.1, by rw [← inv_pow]; exact R.pow_mem h.2.2 n⟩

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (A : Set K) : span S (span R A) = span S A := by
  apply subset_antisymm
  · apply Submodule.span_le.2
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ span S A) (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a z _ hz => ?_) hx
    have e1 : a • z = ((⟨(a : K), h a.2⟩ : S) • z) := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [e1]; exact Submodule.smul_mem _ _ hz
  · exact Submodule.span_mono Submodule.subset_span

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a z _ hz => ?_) hx'
  rw [Algebra.smul_def]; exact R.mul_mem a.2 hz

theorem boundaryConstant_ne_zero {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) : F.ϖ ≠ 0 := fun h => by
  have h1 := F.nrm
  rw [h, map_zero, NNReal.coe_zero] at h1
  exact (Real.exp_pos (-1)).ne h1

theorem valuation_boundaryConstant_le_one {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) : vk F.ϖ ≤ 1 :=
  NNReal.coe_le_coe.1 (by rw [F.nrm, NNReal.coe_one]; exact Real.exp_le_one_iff.2 (by norm_num))

theorem algebraMap_boundaryConstant_mem {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (R : Subalgebra vk.integer K) : algebraMap k K F.ϖ ∈ R :=
  R.algebraMap_mem (⟨F.ϖ, (Valuation.mem_integer_iff _ _).2 (valuation_boundaryConstant_le_one F)⟩ : vk.integer)

theorem exists_dominates_of_isModel {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K} (hW : F.IsAdmissibleBlowup W) {R : Subalgebra vk.integer K}
    (hR : R ∈ W) : ∃ R0 ∈ F.X, Dominates R R0 := by
  obtain ⟨J0, -, rfl⟩ := hW
  obtain ⟨R0, h0, -, -, -, -, -, -, d0⟩ := hR
  exact ⟨R0, h0, d0⟩

theorem pullback_eq_span_boundaryConstant {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R R0 : Subalgebra vk.integer K} (h0 : R0 ∈ F.X) (hd : Dominates R R0) :
    pullback F.X F.π R = span R {algebraMap k K F.ϖ} := by
  unfold pullback
  apply subset_antisymm
  · apply Submodule.span_le.2
    rintro f ⟨R1, h1, d1, hf⟩
    rw [F.const R1 h1] at hf
    have h2 : f ∈ span R (span R1 {algebraMap k K F.ϖ}) := Submodule.subset_span hf
    rwa [span_span_of_le d1.1] at h2
  · apply Submodule.span_le.2
    rintro x (rfl : x = _)
    exact Submodule.subset_span ⟨R0, h0, hd, by rw [F.const R0 h0]; exact Submodule.subset_span rfl⟩

theorem exists_uniformizer_pow_mem_span_algebraMap (R : Subalgebra vk.integer K) {c : k} (hc : c ≠ 0) :
    ∃ N : ℕ, algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N ∈ span R {algebraMap k K c} := by
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_uniformizer_pow_mul_algebraMap_mem R c⁻¹
  refine ⟨N, Submodule.mem_span_singleton.2 ⟨⟨_, hN⟩, ?_⟩⟩
  rw [Algebra.smul_def]
  show algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N * algebraMap k K c⁻¹ * algebraMap k K c = _
  rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, mul_one]

theorem one_mem_span_algebraMap_of_isUnitIn_uniformizer {R : Subalgebra vk.integer K} (hu : IsUnitIn R (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk))) {c : k} (hc : c ≠ 0) :
    (1 : K) ∈ span R {algebraMap k K c} := by
  obtain ⟨N, hN⟩ := exists_uniformizer_pow_mem_span_algebraMap (vk := vk) R hc
  have hN' : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N ∈ Submodule.span R {algebraMap k K c} := hN
  have h1 := Submodule.smul_mem _ (⟨_, (isU_pow hu N).2.2⟩ : R) hN'
  rw [Algebra.smul_def] at h1
  have e : (1 : K) = (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N)⁻¹ * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N :=
    (inv_mul_cancel₀ (isU_pow hu N).2.1).symm
  rw [e]; exact h1

def nonvanishingLocusIdeal (hB : SpecLocalizationProperties vk) (A : Subalgebra vk.integer K) (P : Subalgebra vk.integer K → Prop) : Ideal A where
  carrier := {a | ∀ R ∈ spec A, IsUnitIn R (a : K) → P R}
  add_mem' := fun {a b} ha hb R hR h => (isU_or_isU_of_isU_add hB hR a b h).elim (ha R hR) (hb R hR)
  zero_mem' := fun R _ h => (h.2.1 rfl).elim
  smul_mem' := fun c {a} ha R hR h => ha R hR (isU_of_isU_mul hB hR c a h)

theorem span_subset_ideal {A : Subalgebra vk.integer K} (J : Ideal A) {S : Set K}
    (hS : S ⊆ Subtype.val '' (J : Set A)) : span A S ⊆ Subtype.val '' (J : Set A) := by
  intro x hx
  have hx' : x ∈ Submodule.span A S := hx
  refine Submodule.span_induction (p := fun x _ => x ∈ Subtype.val '' (J : Set A)) (fun y hy => hS hy)
    ⟨0, J.zero_mem, rfl⟩ (fun _ _ _ _ hy hz => ?_) (fun c y _ hy => ?_) hx'
  · obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨z', hz', rfl⟩ := hz
    exact ⟨y' + z', J.add_mem hy' hz', rfl⟩
  · obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨c * y', J.mul_mem_left c hy', by rw [Algebra.smul_def]; rfl⟩

theorem exists_homog_isU_nbhd (hB : SpecLocalizationProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk) {j : ℕ} {G : TorusGrading vk K j}
    {A : Subalgebra vk.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hGA : G.IsHomogeneousSubalgebra A) (P : Subalgebra vk.integer K → Prop)
    (h1 : ∀ R ∈ spec A, P R → ∃ s ∈ A, IsUnitIn R s ∧ ∀ R' ∈ spec A, IsUnitIn R' s → P R')
    (h2 : ∀ p : LocalPresentation vk K, IsTorusPresentation G p → ∀ z ξ, z ∈ spec A → IsGenericTranslate p.τ z ξ → P ξ → P z)
    {R : Subalgebra vk.integer K} (hR : R ∈ spec A) (hPR : P R) :
    ∃ s ∈ A, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G s ∧ IsUnitIn R s ∧ ∀ R' ∈ spec A, IsUnitIn R' s → P R' := by
  classical
  obtain ⟨p, hp⟩ := hT.ex G (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.essFiniteType_of_isPoint ⟨A, hA, hR⟩)
  have hkA : MapsCoeffsInto p.τ (A : Set K) := hT.keeps hp hGA
    ⟨le_rfl, fun x hx => ⟨x, hx, 1, A.one_mem, ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩,
      (div_one x).symm⟩⟩
  have hq_keep : ∀ q ∈ (nonvanishingLocusIdeal hB A P).minimalPrimes, ∀ a : A, a ∈ q → ∀ d, ∀ c : A,
      (c : K) = coeff d (p.τ a) → c ∈ q := by
    intro q hq a ha d c hc
    have hqp : q.IsPrime := hq.1.1
    by_contra hcq
    have hz : localizationAt A q ∈ spec A := ⟨q, hqp, rfl⟩
    have hzL := hB.spec_iff.1 hz
    have hkz : MapsCoeffsInto p.τ (localizationAt A q) := hT.keeps hp hGA hzL.2
    obtain ⟨ξ, hξ⟩ := hK.exists_isGenericTranslate p.τ p.id0 p.lev ⟨A, hA, hz⟩ hkz
    have hξA : ξ ∈ spec A := hB.trans hz hξ.1
    have hzξ : localizationAt A q ≤ ξ := (hB.spec_iff.1 hξ.1).2.1
    have hcz : IsUnitIn (localizationAt A q) (c : K) := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_localizationAt_iff hqp c).2 hcq
    have haξ : IsUnitIn ξ (a : K) := (hξ.2 a (hzL.2.1 a.2)).2 ⟨d, hc ▸ hcz⟩
    obtain ⟨q', hq', hmem', -, -⟩ := hB.atPrime (hB.spec_iff.1 hξA).2.1 hξA
    have hle : q' ≤ q := fun x hx => by
      by_contra hxq
      have hu := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_localizationAt_iff hqp x).2 hxq
      exact (hmem' x).1 hx ⟨hzξ hu.1, hu.2.1, hzξ hu.2.2⟩
    have hbq' : ¬ nonvanishingLocusIdeal hB A P ≤ q' := fun hb => (hmem' a).1 (hq.2 ⟨hq', hb⟩ hle ha) haξ
    obtain ⟨g, hgb, hgq'⟩ := Set.not_subset.1 hbq'
    have hgu : IsUnitIn ξ (g : K) := by
      by_contra hng
      exact hgq' ((hmem' g).2 hng)
    have hPz : P (localizationAt A q) := h2 p hp _ ξ hz hξ (hgb ξ hξA hgu)
    obtain ⟨s, hsA, hsu, hsall⟩ := h1 _ hz hPz
    have hsb : (⟨s, hsA⟩ : A) ∈ nonvanishingLocusIdeal hB A P := fun R' hR' h => hsall R' hR' h
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_localizationAt_iff hqp ⟨s, hsA⟩).1 hsu (hq.1.2 hsb)
  have hrad : ∀ x : A, x ∈ (nonvanishingLocusIdeal hB A P).radical → x ∈ nonvanishingLocusIdeal hB A P := by
    rintro x ⟨n, hn⟩ R' hR' hx
    exact hn R' hR' (by have := isU_pow hx n; simpa using this)
  have hkb : MapsCoeffsInto p.τ (Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A)) := by
    rintro _ ⟨a, hab, rfl⟩ d
    refine ⟨⟨_, hkA _ a.2 d⟩, hrad _ ?_, rfl⟩
    rw [← Ideal.sInf_minimalPrimes]
    exact Submodule.mem_sInf.2 fun q hq => hq_keep q hq a (hq.1.2 hab) d _ rfl
  have hspan : span A (Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A)) =
      Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A) :=
    subset_antisymm (span_subset_ideal _ subset_rfl) Submodule.subset_span
  have hhom := hT.hom_of_keeps hp hGA (by rintro _ ⟨a, -, rfl⟩; exact a.2) hspan hkb
  obtain ⟨s0, hs0A, hs0u, hs0all⟩ := h1 R hR hPR
  have hs0 : s0 ∈ Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A) :=
    ⟨⟨s0, hs0A⟩, fun R' hR' h => hs0all R' hR' h, rfl⟩
  by_cases hex : ∃ f ∈ Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f ∧ IsUnitIn R f
  · obtain ⟨f, ⟨a, hab, rfl⟩, hfh, hfu⟩ := hex
    exact ⟨a, a.2, hfh, hfu, fun R' hR' h => hab R' hR' h⟩
  · exfalso
    obtain ⟨pR, -, hmemR, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
    have hsub : span A {f ∈ Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A) | Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} ⊆
        Subtype.val '' (pR : Set A) := by
      refine span_subset_ideal pR ?_
      rintro _ ⟨⟨a, hab, rfl⟩, hh⟩
      exact ⟨a, (hmemR a).2 fun hu => hex ⟨_, ⟨a, hab, rfl⟩, hh, hu⟩, rfl⟩
    rw [hhom] at hs0
    obtain ⟨a, ha, hae⟩ := hsub hs0
    exact (hmemR a).1 ha (by rw [hae]; exact hs0u)

theorem invSpace_setOf_good_of_isModel (hB : SpecLocalizationProperties vk) (hG2 : GradedSubalgebraProperties vk) (hGC : LogChartNearGoodPoint vk) (hCG : PointsOfLogChartGood vk) (hMo : ModelProperties vk)
    (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk) (hGD : GoodnessDescendsFromGenericTranslate vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K}
    (hW : F.IsAdmissibleBlowup W) : F.G.IsCoveredByHomogeneousCharts {R ∈ W | HasLogCoordinates (pullback F.X F.π) R} := by
  obtain ⟨-, hInv, -, ⟨hI, hII, -⟩, -, hone⟩ := hMo.var hW
  intro R hR
  obtain ⟨A, hA, hGA, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, hS0, hSp⟩ := hI A hA hAW
  have h1 : ∀ R0 ∈ spec A, HasLogCoordinates (pullback F.X F.π) R0 →
      ∃ s ∈ A, IsUnitIn R0 s ∧ ∀ R' ∈ spec A, IsUnitIn R' s → HasLogCoordinates (pullback F.X F.π) R' := by
    intro R0 h0 hg
    obtain ⟨s, hs, hu, -, -, hall⟩ := exists_away_forall_hasLogCoordinates hB hGC hCG hA ⟨S, hSf, hSA, hSp⟩ h0 hg
    obtain ⟨-, hsp⟩ := hB.away_chart hA hs hu.2.1
    exact ⟨s, hs, hu, fun R' hR' hu' => (hall R' (by rw [hsp]; exact ⟨hR', hu'⟩)).2⟩
  have h2 : ∀ p : LocalPresentation vk K, IsTorusPresentation F.G p → ∀ z ξ, z ∈ spec A → IsGenericTranslate p.τ z ξ →
      HasLogCoordinates (pullback F.X F.π) ξ → HasLogCoordinates (pullback F.X F.π) z := by
    rintro p hp z ξ hz hgen ⟨c⟩
    have hξA := hB.trans hz hgen.1
    have hzξ : z ≤ ξ := (hB.spec_iff.1 hgen.1).2.1
    have hkz : MapsCoeffsInto p.τ z := hT.keeps hp hGA (hB.spec_iff.1 hz).2
    have hkπ : MapsCoeffsInto p.τ (pullback F.X F.π z) := (hT.invIdl_iff hp hInv hI).1 hII z (hAW hz)
    obtain ⟨f0, hf0S, hf0⟩ := hS0
    have hπz : pullback F.X F.π z ⊆ z := by
      rw [hSp z hz]; exact span_subset_of_subset fun x hx => (hB.spec_iff.1 hz).2.1 (hSA hx)
    obtain ⟨z0, hz0, dz0⟩ := exists_dominates_of_isModel hW (hAW hz)
    obtain ⟨ξ0, hξ0, dξ0⟩ := exists_dominates_of_isModel hW (hAW hξA)
    have hpz := pullback_eq_span_boundaryConstant F hz0 dz0
    have hpξ := pullback_eq_span_boundaryConstant F hξ0 dξ0
    by_cases hv : IsUnitIn z (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk))
    · obtain ⟨hzX, h1'⟩ := (hone z).1 ⟨hAW hz, by rw [hpz]; exact one_mem_span_algebraMap_of_isUnitIn_uniformizer hv (boundaryConstant_ne_zero F)⟩
      have hg := F.reg z hzX h1'
      show Nonempty (LogCoordinates z (pullback F.X F.π z))
      rw [hpz, ← F.const z hzX]; exact hg
    obtain ⟨N, hN⟩ := exists_uniformizer_pow_mem_span_algebraMap (vk := vk) ξ (boundaryConstant_ne_zero F)
    have hD := hGD p.τ z ξ (pullback F.X F.π) p.id0 p.lev ⟨A, hA, hz⟩ hkz hgen hπz
      ⟨f0, by rw [hSp z hz]; exact Submodule.subset_span hf0S, hf0⟩
      (by rw [hSp ξ hξA, hSp z hz, span_span_of_le hzξ])
      (fun f hf d => ⟨hπz (hkπ f hf d), 1, by rw [pow_one]; exact Submodule.subset_span (hkπ f hf d)⟩)
      ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.algebraMap_uniformizer_mem z, hv⟩ ⟨_, hpz⟩ hkπ
      ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.algebraMap_uniformizer_mem ξ, N, by rw [hpξ]; exact Submodule.subset_span hN⟩
    obtain ⟨c', -⟩ := hD.2.2.2 c
    exact ⟨c'⟩
  obtain ⟨s, hs, hsh, hsu, hsall⟩ := exists_homog_isU_nbhd hB hT hK hA hGA _ h1 h2 hRA hR.2
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hsu.2.1
  refine ⟨away A s, hc, ?_, by rw [hsp]; exact ⟨hRA, hsu⟩, fun R0 h0 => ?_⟩
  · obtain ⟨l, hl⟩ := hsh
    exact hG2.adjoin hGA (by rintro f rfl; exact ⟨-l, F.G.inv l s hl⟩)
  · rw [hsp] at h0
    exact ⟨hAW h0.1, hsall R0 h0.1 h0.2⟩

end

theorem goodOpen_of_torusSeries (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk)
    (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) (hN2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty vk) (hMo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk) (hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk) (hGC : LogChartNearGoodPoint vk)
    (hCG : PointsOfLogChartGood vk) (hSI : SemistableIffSimplexMonoid vk) (hChartExponentMemUnitFace : ChartExponentMemUnitFaceGroup vk) (hT : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties vk) (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk)
    (hGD : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate vk)
    (hCS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.ExistsParametersWithUnitJacobian vk) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.GoodLocusIsOpen vk := by
  intro K _ _ j F W hW
  exact ⟨OpennessOfGoodLocus.isOpenSubspace_setOf_hasLogCoordinates hB hGC hCG hMo hW, invSpace_setOf_good_of_isModel hB hG2 hGC hCG hMo hT hK hGD hW,
    OpennessOfGoodLocus.isOpenSubspace_setOf_isSemistableAt hB hGC hCS hMo hW⟩

end Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.GoodOpenLocus
