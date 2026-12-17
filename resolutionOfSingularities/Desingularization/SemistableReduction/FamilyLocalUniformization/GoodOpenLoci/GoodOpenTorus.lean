import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.OpennessOfSncLocus
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.LogChartAlgebra.AwayLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_or_of_isUnitIn_add (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (a b : A)
    (h : Desingularization.LogRegularModels.IsUnitIn R ((a + b : A) : K)) : Desingularization.LogRegularModels.IsUnitIn R (a : K) ∨ Desingularization.LogRegularModels.IsUnitIn R (b : K) := by
  obtain ⟨p, -, hmem, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
  by_contra hc
  push_neg at hc
  exact (hmem (a + b)).1 (p.add_mem ((hmem a).2 hc.1) ((hmem b).2 hc.2)) h

theorem isUnitIn_of_isUnitIn_mul (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (c a : A)
    (h : Desingularization.LogRegularModels.IsUnitIn R ((c * a : A) : K)) : Desingularization.LogRegularModels.IsUnitIn R (a : K) := by
  obtain ⟨p, -, hmem, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
  by_contra hc
  exact (hmem (c * a)).1 (p.mul_mem_left c ((hmem a).2 hc)) h

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem h.1 n, pow_ne_zero n h.2.1, by rw [← inv_pow]; exact R.pow_mem h.2.2 n⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R A) = Desingularization.LogRegularModels.spanIn S A := by
  apply subset_antisymm
  · apply Submodule.span_le.2
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ Desingularization.LogRegularModels.spanIn S A) (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a z _ hz => ?_) hx
    have e1 : a • z = ((⟨(a : K), h a.2⟩ : S) • z) := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [e1]; exact Submodule.smul_mem _ _ hz
  · exact Submodule.span_mono Submodule.subset_span

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a z _ hz => ?_) hx'
  rw [Algebra.smul_def]; exact R.mul_mem a.2 hz

def nonvanishingLocusIdeal (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (A : Subalgebra k K) (P : Subalgebra k K → Prop) : Ideal A where
  carrier := {a | ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.IsUnitIn R (a : K) → P R}
  add_mem' := fun {a b} ha hb R hR h => (Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.isUnitIn_or_of_isUnitIn_add hB hR a b h).elim (ha R hR) (hb R hR)
  zero_mem' := fun R _ h => (h.2.1 rfl).elim
  smul_mem' := fun c {a} ha R hR h => ha R hR (Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.isUnitIn_of_isUnitIn_mul hB hR c a h)

theorem spanIn_subset_ideal {A : Subalgebra k K} (J : Ideal A) {S : Set K}
    (hS : S ⊆ Subtype.val '' (J : Set A)) : Desingularization.LogRegularModels.spanIn A S ⊆ Subtype.val '' (J : Set A) := by
  intro x hx
  have hx' : x ∈ Submodule.span A S := hx
  refine Submodule.span_induction (p := fun x _ => x ∈ Subtype.val '' (J : Set A)) (fun y hy => hS hy)
    ⟨0, J.zero_mem, rfl⟩ (fun _ _ _ _ hy hz => ?_) (fun c y _ hy => ?_) hx'
  · obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨z', hz', rfl⟩ := hz
    exact ⟨y' + z', J.add_mem hy' hz', rfl⟩
  · obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨c * y', J.mul_mem_left c hy', by rw [Algebra.smul_def]; rfl⟩

theorem exists_isHomogeneous_basicOpen_of_genericTranslate (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hT : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hK : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j}
    {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hGA : G.IsInvariant A) (P : Subalgebra k K → Prop)
    (h1 : ∀ R ∈ Desingularization.LogRegularModels.spec A, P R → ∃ s ∈ A, Desingularization.LogRegularModels.IsUnitIn R s ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.IsUnitIn R' s → P R')
    (h2 : ∀ p : Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K, Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation G p → ∀ z ξ, z ∈ Desingularization.LogRegularModels.spec A → Desingularization.SemistableReduction.BallFamilies.IsGenericTranslate p.τ z ξ → P ξ → P z)
    {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hPR : P R) :
    ∃ s ∈ A, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G s ∧ Desingularization.LogRegularModels.IsUnitIn R s ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.IsUnitIn R' s → P R' := by
  classical
  obtain ⟨p, hp⟩ := hT.ex G
  have hkA : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (A : Set K) := hT.keeps hp hGA
    ⟨le_rfl, fun x hx => ⟨x, hx, 1, A.one_mem, ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩,
      (div_one x).symm⟩⟩
  have hq_keep : ∀ q ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P).minimalPrimes, ∀ a : A, a ∈ q → ∀ d, ∀ c : A,
      (c : K) = coeff d (p.τ a) → c ∈ q := by
    intro q hq a ha d c hc
    have hqp : q.IsPrime := hq.1.1
    by_contra hcq
    have hz : Desingularization.LogRegularModels.localizationAt A q ∈ Desingularization.LogRegularModels.spec A := ⟨q, hqp, rfl⟩
    have hzL := hB.spec_iff.1 hz
    have hkz : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (Desingularization.LogRegularModels.localizationAt A q) := hT.keeps hp hGA hzL.2
    obtain ⟨ξ, hξ⟩ := hK.exists_isGenericTranslate p.τ p.id0 ⟨A, hA, hz⟩ hkz
    have hξA : ξ ∈ Desingularization.LogRegularModels.spec A := hB.trans hz hξ.1
    have hzξ : Desingularization.LogRegularModels.localizationAt A q ≤ ξ := (hB.spec_iff.1 hξ.1).2.1
    have hcz : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A q) (c : K) := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hqp c).2 hcq
    have haξ : Desingularization.LogRegularModels.IsUnitIn ξ (a : K) := (hξ.2 a (hzL.2.1 a.2)).2 ⟨d, hc ▸ hcz⟩
    obtain ⟨q', hq', hmem', -, -⟩ := hB.atPrime (hB.spec_iff.1 hξA).2.1 hξA
    have hle : q' ≤ q := fun x hx => by
      by_contra hxq
      have hu := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hqp x).2 hxq
      exact (hmem' x).1 hx ⟨hzξ hu.1, hu.2.1, hzξ hu.2.2⟩
    have hbq' : ¬ Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P ≤ q' := fun hb => (hmem' a).1 (hq.2 ⟨hq', hb⟩ hle ha) haξ
    obtain ⟨g, hgb, hgq'⟩ := Set.not_subset.1 hbq'
    have hgu : Desingularization.LogRegularModels.IsUnitIn ξ (g : K) := by
      by_contra hng
      exact hgq' ((hmem' g).2 hng)
    have hPz : P (Desingularization.LogRegularModels.localizationAt A q) := h2 p hp _ ξ hz hξ (hgb ξ hξA hgu)
    obtain ⟨s, hsA, hsu, hsall⟩ := h1 _ hz hPz
    have hsb : (⟨s, hsA⟩ : A) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P := fun R' hR' h => hsall R' hR' h
    exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hqp ⟨s, hsA⟩).1 hsu (hq.1.2 hsb)
  have hrad : ∀ x : A, x ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P).radical → x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P := by
    rintro x ⟨n, hn⟩ R' hR' hx
    exact hn R' hR' (by have := Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.isUnitIn_pow hx n; simpa using this)
  have hkb : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (Subtype.val '' ((Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P : Ideal A) : Set A)) := by
    rintro _ ⟨a, hab, rfl⟩ d
    refine ⟨⟨_, hkA _ a.2 d⟩, hrad _ ?_, rfl⟩
    rw [← Ideal.sInf_minimalPrimes]
    exact Submodule.mem_sInf.2 fun q hq => hq_keep q hq a (hq.1.2 hab) d _ rfl
  have hspan : Desingularization.LogRegularModels.spanIn A (Subtype.val '' ((Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P : Ideal A) : Set A)) =
      Subtype.val '' ((Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P : Ideal A) : Set A) :=
    subset_antisymm (Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.spanIn_subset_ideal _ subset_rfl) Submodule.subset_span
  have hhom := hT.hom_of_keeps hp hGA (by rintro _ ⟨a, -, rfl⟩; exact a.2) hspan hkb
  obtain ⟨s0, hs0A, hs0u, hs0all⟩ := h1 R hR hPR
  have hs0 : s0 ∈ Subtype.val '' ((Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P : Ideal A) : Set A) :=
    ⟨⟨s0, hs0A⟩, fun R' hR' h => hs0all R' hR' h, rfl⟩
  by_cases hex : ∃ f ∈ Subtype.val '' ((Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P : Ideal A) : Set A), Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f ∧ Desingularization.LogRegularModels.IsUnitIn R f
  · obtain ⟨f, ⟨a, hab, rfl⟩, hfh, hfu⟩ := hex
    exact ⟨a, a.2, hfh, hfu, fun R' hR' h => hab R' hR' h⟩
  · exfalso
    obtain ⟨pR, -, hmemR, -, -⟩ := hB.atPrime (hB.spec_iff.1 hR).2.1 hR
    have hsub : Desingularization.LogRegularModels.spanIn A {f ∈ Subtype.val '' ((Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.nonvanishingLocusIdeal hB A P : Ideal A) : Set A) | Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f} ⊆
        Subtype.val '' (pR : Set A) := by
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.spanIn_subset_ideal pR ?_
      rintro _ ⟨⟨a, hab, rfl⟩, hh⟩
      exact ⟨a, (hmemR a).2 fun hu => hex ⟨_, ⟨a, hab, rfl⟩, hh, hu⟩, rfl⟩
    rw [hhom] at hs0
    obtain ⟨a, ha, hae⟩ := hsub hs0
    exact (hmemR a).1 ha (by rw [hae]; exact hs0u)

theorem invSpace_good_pullback_of_isModel (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG2 : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) (hGC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hCG : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k) (hMo : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k)
    (hT : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hK : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) (hGD : Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K}
    (hW : F.IsNormalizedBlowupModel W) : F.G.IsCoveredByInvariantCharts {R ∈ W | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R} := by
  obtain ⟨-, hInv, -, ⟨hI, hII, -⟩, -⟩ := hMo.var hW
  intro R hR
  obtain ⟨A, hA, hGA, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, hS0, hSp⟩ := hI A hA hAW
  have h1 : ∀ R0 ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R0 →
      ∃ s ∈ A, Desingularization.LogRegularModels.IsUnitIn R0 s ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.IsUnitIn R' s → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R' := by
    intro R0 h0 hg
    obtain ⟨s, hs, hu, -, -, hall⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.exists_away_nbhd_subset_good hB hGC hCG hA ⟨S, hSf, hSA, hSp⟩ h0 hg
    obtain ⟨-, hsp⟩ := hB.away_chart hA hs hu.2.1
    exact ⟨s, hs, hu, fun R' hR' hu' => (hall R' (by rw [hsp]; exact ⟨hR', hu'⟩)).2⟩
  have h2 : ∀ p : Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K, Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation F.G p → ∀ z ξ, z ∈ Desingularization.LogRegularModels.spec A → Desingularization.SemistableReduction.BallFamilies.IsGenericTranslate p.τ z ξ →
      Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) z := by
    rintro p hp z ξ hz hgen ⟨c⟩
    have hξA := hB.trans hz hgen.1
    have hzξ : z ≤ ξ := (hB.spec_iff.1 hgen.1).2.1
    have hkz : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ z := hT.keeps hp hGA (hB.spec_iff.1 hz).2
    have hkπ : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (Desingularization.LogRegularModels.pullback F.X F.π z) := (hT.invIdl_iff hp hInv hI).1 hII z (hAW hz)
    obtain ⟨f0, hf0S, hf0⟩ := hS0
    have hπz : Desingularization.LogRegularModels.pullback F.X F.π z ⊆ z := by
      rw [hSp z hz]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.spanIn_subset_of_subset fun x hx => (hB.spec_iff.1 hz).2.1 (hSA hx)
    have hD := hGD p.τ z ξ (Desingularization.LogRegularModels.pullback F.X F.π) p.id0 ⟨A, hA, hz⟩ hkz hgen hπz
      ⟨f0, by rw [hSp z hz]; exact Submodule.subset_span hf0S, hf0⟩
      (by rw [hSp ξ hξA, hSp z hz, Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.spanIn_spanIn_of_le hzξ])
      (fun f hf d => ⟨hπz (hkπ f hf d), 1, by rw [pow_one]; exact Submodule.subset_span (hkπ f hf d)⟩)
    obtain ⟨c', -⟩ := hD.2.2.2 c
    exact ⟨c'⟩
  obtain ⟨s, hs, hsh, hsu, hsall⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.exists_isHomogeneous_basicOpen_of_genericTranslate hB hT hK hA hGA _ h1 h2 hRA hR.2
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hsu.2.1
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A s, hc, ?_, by rw [hsp]; exact ⟨hRA, hsu⟩, fun R0 h0 => ?_⟩
  · obtain ⟨l, hl⟩ := hsh
    exact hG2.adjoin hGA (by rintro f rfl; exact ⟨-l, F.G.inv l s hl⟩)
  · rw [hsp] at h0
    exact ⟨hAW h0.1, hsall R0 h0.1 h0.2⟩

end

theorem goodOpen_of_torusSeries (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG2 : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k)
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) (hN2 : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties k) (hMo : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) (hPt : Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties k) (hGC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hCG : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k) (hSI : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffMonoidFree k) (hUnitExponentMemFaceGroup : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitMonomialExponentMemUnitFaceGroup k) (hT : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hK : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k)
    (hGD : Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate k) : Desingularization.SemistableReduction.BallPresentations.GoodLocusIsOpen k := by
  intro K _ _ j F W hW
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.isOpenIn_good_locus hB hGC hCG hMo hW, Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus.invSpace_good_pullback_of_isModel hB hG2 hGC hCG hMo hT hK hGD hW,
    Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.isOpenIn_snc_locus hB hGC hCG hUnitExponentMemFaceGroup hSI hMo hW⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.OneParameterFlows.GoodOpenLocus
