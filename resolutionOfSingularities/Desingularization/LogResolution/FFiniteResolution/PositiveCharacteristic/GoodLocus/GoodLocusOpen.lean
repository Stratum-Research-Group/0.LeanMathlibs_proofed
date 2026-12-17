import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SimpleNormalCrossingsLocusOpen
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GoodOpenLocus.OpennessOfGoodLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_or_isUnitIn_of_isUnitIn_add (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (hR : R ∈ spec A) (a b : A)
    (h : IsUnitIn R ((a + b : A) : K)) : IsUnitIn R (a : K) ∨ IsUnitIn R (b : K) := by
  obtain ⟨p, -, hmem, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
  by_contra hc
  push_neg at hc
  exact (hmem (a + b)).1 (p.add_mem ((hmem a).2 hc.1) ((hmem b).2 hc.2)) h

theorem isUnitIn_right_of_isUnitIn_mul (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (hR : R ∈ spec A) (c a : A)
    (h : IsUnitIn R ((c * a : A) : K)) : IsUnitIn R (a : K) := by
  obtain ⟨p, -, hmem, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
  by_contra hc
  exact (hmem (c * a)).1 (p.mul_mem_left c ((hmem a).2 hc)) h

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem h.1 n, pow_ne_zero n h.2.1, by rw [← inv_pow]; exact R.pow_mem h.2.2 n⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn S (spanIn R A) = spanIn S A := by
  apply subset_antisymm
  · apply Submodule.span_le.2
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ spanIn S A) (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a z _ hz => ?_) hx
    have e1 : a • z = ((⟨(a : K), h a.2⟩ : S) • z) := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [e1]; exact Submodule.smul_mem _ _ hz
  · exact Submodule.span_mono Submodule.subset_span

theorem spanIn_subset_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a z _ hz => ?_) hx'
  rw [Algebra.smul_def]; exact R.mul_mem a.2 hz

def nonvanishingLocusIdeal (hB : SubalgebraSpecProperties k) (A : Subalgebra k K) (P : Subalgebra k K → Prop) : Ideal A where
  carrier := {a | ∀ R ∈ spec A, IsUnitIn R (a : K) → P R}
  add_mem' := fun {a b} ha hb R hR h => (isUnitIn_or_isUnitIn_of_isUnitIn_add hB hR a b h).elim (ha R hR) (hb R hR)
  zero_mem' := fun R _ h => (h.2.1 rfl).elim
  smul_mem' := fun c {a} ha R hR h => ha R hR (isUnitIn_right_of_isUnitIn_mul hB hR c a h)

theorem spanIn_subset_ideal {A : Subalgebra k K} (J : Ideal A) {S : Set K}
    (hS : S ⊆ Subtype.val '' (J : Set A)) : spanIn A S ⊆ Subtype.val '' (J : Set A) := by
  intro x hx
  have hx' : x ∈ Submodule.span A S := hx
  refine Submodule.span_induction (p := fun x _ => x ∈ Subtype.val '' (J : Set A)) (fun y hy => hS hy)
    ⟨0, J.zero_mem, rfl⟩ (fun _ _ _ _ hy hz => ?_) (fun c y _ hy => ?_) hx'
  · obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨z', hz', rfl⟩ := hz
    exact ⟨y' + z', J.add_mem hy' hz', rfl⟩
  · obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨c * y', J.mul_mem_left c hy', by rw [Algebra.smul_def]; rfl⟩

theorem exists_isHomogeneous_isUnitIn_forall_of_descends (hB : SubalgebraSpecProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k) {j : ℕ} {G : TorusGrading k K j}
    {A : Subalgebra k K} (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) (hGA : G.IsGradedSubalgebra A) (P : Subalgebra k K → Prop)
    (h1 : ∀ R ∈ spec A, P R → ∃ s ∈ A, IsUnitIn R s ∧ ∀ R' ∈ spec A, IsUnitIn R' s → P R')
    (h2 : ∀ p : LocalPresentation k K, IsTorusPresentation G p → ∀ z ξ, z ∈ spec A → IsGenericTranslate p.τ z ξ → P ξ → P z)
    {R : Subalgebra k K} (hR : R ∈ spec A) (hPR : P R) :
    ∃ s ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G s ∧ IsUnitIn R s ∧ ∀ R' ∈ spec A, IsUnitIn R' s → P R' := by
  classical
  obtain ⟨p, hp⟩ := hT.ex G
  have hkA : Preserves p.τ (A : Set K) := hT.keeps hp hGA
    ⟨le_rfl, fun x hx => ⟨x, hx, 1, A.one_mem, ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩,
      (div_one x).symm⟩⟩
  have hq_keep : ∀ q ∈ (nonvanishingLocusIdeal hB A P).minimalPrimes, ∀ a : A, a ∈ q → ∀ d, ∀ c : A,
      (c : K) = coeff d (p.τ a) → c ∈ q := by
    intro q hq a ha d c hc
    have hqp : q.IsPrime := hq.1.1
    by_contra hcq
    have hz : localizationAt A q ∈ spec A := ⟨q, hqp, rfl⟩
    have hzL := hB.spec_iff.1 hz
    have hkz : Preserves p.τ (localizationAt A q) := hT.keeps hp hGA hzL.2
    obtain ⟨ξ, hξ⟩ := hK.exists_isGenericTranslate p.τ p.id0 ⟨A, hA, hz⟩ hkz
    have hξA : ξ ∈ spec A := hB.trans hz hξ.1
    have hzξ : localizationAt A q ≤ ξ := (hB.spec_iff.1 hξ.1).2.1
    have hcz : IsUnitIn (localizationAt A q) (c : K) := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hqp c).2 hcq
    have haξ : IsUnitIn ξ (a : K) := (hξ.2 a (hzL.2.1 a.2)).2 ⟨d, hc ▸ hcz⟩
    obtain ⟨q', hq', hmem', -, -⟩ := hB.atPrime (hB.spec_iff.1 hξA).2.1 hξA
    have hle : q' ≤ q := fun x hx => by
      by_contra hxq
      have hu := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hqp x).2 hxq
      exact (hmem' x).1 hx ⟨hzξ hu.1, hu.2.1, hzξ hu.2.2⟩
    have hbq' : ¬ nonvanishingLocusIdeal hB A P ≤ q' := fun hb => (hmem' a).1 (hq.2 ⟨hq', hb⟩ hle ha) haξ
    obtain ⟨g, hgb, hgq'⟩ := Set.not_subset.1 hbq'
    have hgu : IsUnitIn ξ (g : K) := by
      by_contra hng
      exact hgq' ((hmem' g).2 hng)
    have hPz : P (localizationAt A q) := h2 p hp _ ξ hz hξ (hgb ξ hξA hgu)
    obtain ⟨s, hsA, hsu, hsall⟩ := h1 _ hz hPz
    have hsb : (⟨s, hsA⟩ : A) ∈ nonvanishingLocusIdeal hB A P := fun R' hR' h => hsall R' hR' h
    exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hqp ⟨s, hsA⟩).1 hsu (hq.1.2 hsb)
  have hrad : ∀ x : A, x ∈ (nonvanishingLocusIdeal hB A P).radical → x ∈ nonvanishingLocusIdeal hB A P := by
    rintro x ⟨n, hn⟩ R' hR' hx
    exact hn R' hR' (by have := isUnitIn_pow hx n; simpa using this)
  have hkb : Preserves p.τ (Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A)) := by
    rintro _ ⟨a, hab, rfl⟩ d
    refine ⟨⟨_, hkA _ a.2 d⟩, hrad _ ?_, rfl⟩
    rw [← Ideal.sInf_minimalPrimes]
    exact Submodule.mem_sInf.2 fun q hq => hq_keep q hq a (hq.1.2 hab) d _ rfl
  have hspan : spanIn A (Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A)) =
      Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A) :=
    subset_antisymm (spanIn_subset_ideal _ subset_rfl) Submodule.subset_span
  have hhom := hT.hom_of_keeps hp hGA (by rintro _ ⟨a, -, rfl⟩; exact a.2) hspan hkb
  obtain ⟨s0, hs0A, hs0u, hs0all⟩ := h1 R hR hPR
  have hs0 : s0 ∈ Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A) :=
    ⟨⟨s0, hs0A⟩, fun R' hR' h => hs0all R' hR' h, rfl⟩
  by_cases hex : ∃ f ∈ Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A), Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f ∧ IsUnitIn R f
  · obtain ⟨f, ⟨a, hab, rfl⟩, hfh, hfu⟩ := hex
    exact ⟨a, a.2, hfh, hfu, fun R' hR' h => hab R' hR' h⟩
  · exfalso
    obtain ⟨pR, -, hmemR, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
    have hsub : spanIn A {f ∈ Subtype.val '' ((nonvanishingLocusIdeal hB A P : Ideal A) : Set A) | Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f} ⊆
        Subtype.val '' (pR : Set A) := by
      refine spanIn_subset_ideal pR ?_
      rintro _ ⟨⟨a, hab, rfl⟩, hh⟩
      exact ⟨a, (hmemR a).2 fun hu => hex ⟨_, ⟨a, hab, rfl⟩, hh, hu⟩, rfl⟩
    rw [hhom] at hs0
    obtain ⟨a, ha, hae⟩ := hsub hs0
    exact (hmemR a).1 ha (by rw [hae]; exact hs0u)

theorem isCoveredByCharts_setOf_isLogRegular_of_isNormalizedBlowup (hB : SubalgebraSpecProperties k) (hG2 : GradedSubalgebraProperties k) (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hMo : ModelProperties k)
    (hT : TorusPresentationProperties k) (hK : PreservationProperties k) (hGD : GoodnessDescendsFromGenericTranslate k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K}
    (hW : F.IsNormalizedBlowup W) : F.G.IsCoveredByGradedCharts {R ∈ W | IsLogRegular (pullback F.X F.π) R} := by
  obtain ⟨-, hInv, -, ⟨hI, hII, -⟩, -⟩ := hMo.var hW
  intro R hR
  obtain ⟨A, hA, hGA, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, hS0, hSp⟩ := hI A hA hAW
  have h1 : ∀ R0 ∈ spec A, IsLogRegular (pullback F.X F.π) R0 →
      ∃ s ∈ A, IsUnitIn R0 s ∧ ∀ R' ∈ spec A, IsUnitIn R' s → IsLogRegular (pullback F.X F.π) R' := by
    intro R0 h0 hg
    obtain ⟨s, hs, hu, -, -, hall⟩ := exists_basicOpen_isLogRegular hB hGC hCG hA ⟨S, hSf, hSA, hSp⟩ h0 hg
    obtain ⟨-, hsp⟩ := hB.away_chart hA hs hu.2.1
    exact ⟨s, hs, hu, fun R' hR' hu' => (hall R' (by rw [hsp]; exact ⟨hR', hu'⟩)).2⟩
  have h2 : ∀ p : LocalPresentation k K, IsTorusPresentation F.G p → ∀ z ξ, z ∈ spec A → IsGenericTranslate p.τ z ξ →
      IsLogRegular (pullback F.X F.π) ξ → IsLogRegular (pullback F.X F.π) z := by
    rintro p hp z ξ hz hgen ⟨c⟩
    have hξA := hB.trans hz hgen.1
    have hzξ : z ≤ ξ := (hB.spec_iff.1 hgen.1).2.1
    have hkz : Preserves p.τ z := hT.keeps hp hGA (hB.spec_iff.1 hz).2
    have hkπ : Preserves p.τ (pullback F.X F.π z) := (hT.invIdl_iff hp hInv hI).1 hII z (hAW hz)
    obtain ⟨f0, hf0S, hf0⟩ := hS0
    have hπz : pullback F.X F.π z ⊆ z := by
      rw [hSp z hz]; exact spanIn_subset_self fun x hx => (hB.spec_iff.1 hz).2.1 (hSA hx)
    have hD := hGD p.τ z ξ (pullback F.X F.π) p.id0 ⟨A, hA, hz⟩ hkz hgen hπz
      ⟨f0, by rw [hSp z hz]; exact Submodule.subset_span hf0S, hf0⟩
      (by rw [hSp ξ hξA, hSp z hz, spanIn_spanIn_of_le hzξ])
      (fun f hf d => ⟨hπz (hkπ f hf d), 1, by rw [pow_one]; exact Submodule.subset_span (hkπ f hf d)⟩)
    obtain ⟨c', -⟩ := hD.2.2.2 c
    exact ⟨c'⟩
  obtain ⟨s, hs, hsh, hsu, hsall⟩ := exists_isHomogeneous_isUnitIn_forall_of_descends hB hT hK hA hGA _ h1 h2 hRA hR.2
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hsu.2.1
  refine ⟨localizationAway A s, hc, ?_, by rw [hsp]; exact ⟨hRA, hsu⟩, fun R0 h0 => ?_⟩
  · obtain ⟨l, hl⟩ := hsh
    exact hG2.adjoin hGA (by rintro f rfl; exact ⟨-l, F.G.inv l s hl⟩)
  · rw [hsp] at h0
    exact ⟨hAW h0.1, hsall R0 h0.1 h0.2⟩

end

theorem goodLocusIsOpen_of_torusPresentationProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hG2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties k)
    (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties k) (hN2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties k) (hMo : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hSI : SncIffFreeMonoid k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hT : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties k) (hK : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PreservationProperties k)
    (hGD : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate k) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GoodLocusIsOpen k := by
  intro K _ _ j F W hW
  exact ⟨OpennessOfLogRegularLocus.isOpenIn_setOf_isLogRegular hB hGC hCG hMo hW, isCoveredByCharts_setOf_isLogRegular_of_isNormalizedBlowup hB hG2 hGC hCG hMo hT hK hGD hW,
    OpennessOfLogRegularLocus.isOpenIn_isSimpleNormalCrossingsAt hB hGC hCG hUnitExponentMemUnitFace hSI hMo hW⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GoodOpenLocus.OpennessOfGoodLocus
