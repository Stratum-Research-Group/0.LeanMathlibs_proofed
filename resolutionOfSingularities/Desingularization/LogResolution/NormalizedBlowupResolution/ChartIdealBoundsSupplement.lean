import Desingularization.SemistableReduction.RegularSncBlowups.NormalizedBlowupFromLocalRefinement
import Desingularization.SemistableReduction.RegularSncBlowups.RegularSncBlowupOfNormalizationIdeal
import Desingularization.SemistableReduction.RegularSncBlowups.ResolutionByOneBlowupFromLocal
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecomposition
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBounds
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraSupplement

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts
open Desingularization.SemistableReduction.RegularSncBlowups Desingularization.SemistableReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u
open IntegralClosureBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_image_pow_le_span_image_ideal_pow {A : Subalgebra k K} {R : Type u} [CommRing R] (ψ : R →+* K) (I : Ideal R) (n : ℕ) :
    Submodule.span A (ψ '' (I : Set R)) ^ n ≤ Submodule.span A (ψ '' ((I ^ n : Ideal R) : Set R)) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨1, by simp, map_one ψ⟩
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb, map_mul ψ a b⟩

theorem exists_mem_ideal_eq_of_mem_span_image {A : Subalgebra k K} {R : Type u} [CommRing R] (ψ : R →+* K)
    (hA : ∀ a ∈ A, ∃ r, ψ r = a) (I : Ideal R) {x : K}
    (hx : x ∈ Submodule.span A (ψ '' (I : Set R))) : ∃ g ∈ I, ψ g = x := by
  induction hx using Submodule.span_induction with
  | mem t ht => obtain ⟨g, hg, rfl⟩ := ht; exact ⟨g, hg, rfl⟩
  | zero => exact ⟨0, I.zero_mem, map_zero ψ⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg, rfl⟩ := ha
    obtain ⟨h, hh, rfl⟩ := hb
    exact ⟨g + h, I.add_mem hg hh, map_add ψ g h⟩
  | smul c b _ hb =>
    obtain ⟨g, hg, rfl⟩ := hb
    obtain ⟨r, hr⟩ := hA c c.2
    exact ⟨r * g, I.mul_mem_left r hg, by rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hr]⟩

theorem mul_mem_image_of_mem_span_pow_of_pow_le {A B : Subalgebra k K} {R : Type u} [CommRing R] (ψ : R →+* K) (hA : ∀ a ∈ A, ∃ r, ψ r = a)
    (I e : Ideal R) {c : Set K} (hc : Submodule.span A c = Submodule.span A (ψ '' (I : Set R)))
    {n : ℕ} (hn : I ^ n ≤ e) {s₀ : ℕ}
    (hcond : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span A c ^ s : Submodule A K) : Set K), ∀ h ∈ B, x * h ∈ A) :
    ∀ s ≥ s₀ + n, ∀ x ∈ ((Submodule.span A c ^ s : Submodule A K) : Set K), ∀ h ∈ B,
      x * h ∈ ψ '' (e : Set R) := by
  intro s hs x hx h hh
  obtain ⟨t, rfl⟩ : ∃ t, s = n + t := ⟨s - n, by omega⟩
  have ht : s₀ ≤ t := by omega
  rw [SetLike.mem_coe, pow_add] at hx
  refine exists_mem_ideal_eq_of_mem_span_image ψ hA e ?_
  refine Submodule.mul_induction_on (C := fun x => x * h ∈ Submodule.span A (ψ '' (e : Set R))) hx ?_ ?_
  · intro y hy z hz
    have hzh : z * h ∈ A := hcond t ht z hz h hh
    have hy' : y ∈ Submodule.span A (ψ '' (e : Set R)) := by
      rw [hc] at hy
      exact (Submodule.span_mono (Set.image_mono hn) (span_image_pow_le_span_image_ideal_pow ψ I n hy))
    have := Submodule.smul_mem _ (⟨z * h, hzh⟩ : A) hy'
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    convert this using 1
    simp only; ring
  · intro x y hx hy
    rw [add_mul]; exact Submodule.add_mem _ hx hy

end Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts

namespace Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts
open Desingularization.SemistableReduction.RegularSncBlowups Desingularization.SemistableReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u
open IntegralClosureBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : FunctionFieldModel X₀ k K)

theorem exists_ne_zero_mem_of_genericPoint_not_mem_support (I₀ : X₀.IdealSheafData) (hgen : genericPoint X₀ ∉ I₀.support) {U : X₀.Opens}
    (hη : genericPoint X₀ ∈ U) {c : Set K}
    (hc : ∀ x ∈ U, M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) c) : ∃ g ∈ c, g ≠ 0 := by
  by_contra hn
  have h : ∀ g ∈ c, g = 0 := fun g hg => by_contra fun hg0 => hn ⟨g, hg, hg0⟩
  have h1 : (1 : K) ∈ M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra (genericPoint X₀)) := Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M₀ hgen
  rw [hc _ hη] at h1
  have h0 := (Submodule.span_eq_bot (R := M₀.stalkSubalgebra (genericPoint X₀)) (s := c)).2 h
  simp only [_root_.Desingularization.LogRegularModels.spanIn, h0, Submodule.bot_coe, Set.mem_singleton_iff, one_ne_zero] at h1

theorem exists_finite_generators_span_eq_image_ideal [Desingularization.PerfectBaseField k] (hIA : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealOfIdealSheafEqSpanSections k) (I₀ : X₀.IdealSheafData) (U : X₀.affineOpens)
    (hη : genericPoint X₀ ∈ (U : X₀.Opens)) :
    ∃ c : Set K, c.Finite ∧ c ⊆ SectionSubalgebras.sectionsSubalgebra M₀ U hη ∧
      (∀ x ∈ (U : X₀.Opens), M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) c) ∧
      Submodule.span (SectionSubalgebras.sectionsSubalgebra M₀ U hη) c = Submodule.span (SectionSubalgebras.sectionsSubalgebra M₀ U hη)
        (SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (I₀.ideal U : Set Γ(X₀, (U : X₀.Opens)))) := by
  have : Algebra.FiniteType k (SectionSubalgebras.sectionsSubalgebra M₀ U hη) := (Subalgebra.fg_iff_finiteType _).1 (sectionsSubalgebra_fg M₀ U.2 hη)
  have := Algebra.FiniteType.isNoetherianRing k (SectionSubalgebras.sectionsSubalgebra M₀ U hη)
  have hS0 : SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (I₀.ideal U : Set Γ(X₀, (U : X₀.Opens))) ⊆ SectionSubalgebras.sectionsSubalgebra M₀ U hη := by
    rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  obtain ⟨T, hTS, hTf, hTe⟩ := (ChartProperties.subalgebraSpectrumProperties k).fin_span inferInstance hS0
  refine ⟨T, hTf, hTS.trans hS0, fun x hx => ?_, SetLike.coe_injective hTe⟩
  have hle : SectionSubalgebras.sectionsSubalgebra M₀ U hη ≤ M₀.stalkSubalgebra x := SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra M₀ hx
  rw [hIA X₀ M₀ I₀ U hη x hx, ← Domination.spanIn_spanIn hle, ← hTe, Domination.spanIn_spanIn hle]

structure _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealBoundCharts.ChartWithIdealBound (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (I₀ e : X₀.IdealSheafData) extends _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀ where
  ecd : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span (SectionSubalgebras.sectionsSubalgebra M₀ U hη) c ^ s : Submodule (SectionSubalgebras.sectionsSubalgebra M₀ U hη) K) : Set K),
    ∀ h ∈ _root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη),
      x * h ∈ SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (e.ideal U : Set Γ(X₀, (U : X₀.Opens)))

theorem exists_chartWithIdealBound_mem [Desingularization.PerfectBaseField k] [QuasiSeparatedSpace X₀] [IsLocallyNoetherian X₀] (hNF : NormalizationFinite k)
    (hIA : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealOfIdealSheafEqSpanSections k) (hCond : _root_.Desingularization.SemistableReduction.RegularSncBlowups.ConductorContainsPow k) (I₀ e : X₀.IdealSheafData)
    (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hgen : genericPoint X₀ ∉ I₀.support) (he : (e.support : Set X₀) ⊆ I₀.support)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks J) (y : X₀) :
    ∃ ch : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealBoundCharts.ChartWithIdealBound M₀ J I₀ e, y ∈ (ch.U : X₀.Opens) := by
  obtain ⟨U, hU, hy⟩ := SectionSubalgebras.exists_isAffineOpen_mem y
  have hη : genericPoint X₀ ∈ U := SectionSubalgebras.genericPoint_mem hy
  obtain ⟨c, hcf, hcs, hcg, hcsp⟩ := exists_finite_generators_span_eq_image_ideal M₀ hIA I₀ ⟨U, hU⟩ hη
  have hch := (hNF (sectionsSubalgebra_fg M₀ hU hη) (spansFractionField_sectionsSubalgebra M₀ hU hη)).1
  obtain ⟨S, hSf, hSs, -, hSg⟩ := hJ _ hch (spec_normalization_subset_spaceOfStalks M₀ hNF hU hη)
  obtain ⟨s₀, hs₀⟩ := hCond (SectionSubalgebras.sectionsSubalgebra M₀ U hη) c (sectionsSubalgebra_fg M₀ hU hη) (spansFractionField_sectionsSubalgebra M₀ hU hη) hcf hcs (by
    rintro R hR ⟨g, hg, hu⟩ z hz
    obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hU hη hR
    have h1 : (1 : K) ∈ M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) := by
      rw [hcg x hx]
      have := Submodule.smul_mem (Submodule.span (M₀.stalkSubalgebra x) c) (⟨g⁻¹, hu.2.2⟩ : M₀.stalkSubalgebra x)
        (Submodule.subset_span hg)
      rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at this
    have hreg : IsRegularLocalRing (X₀.presheaf.stalk x) := by
      by_contra hn; exact notMemSupportOfOneMemIdeal k K X₀ M₀ I₀ x h1 (hnr x hn)
    exact Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Normalization.spansFractionField_stalkSubalgebra M₀ x)
      (isIntegrallyClosed_of_isRegular k K X₀ M₀ x ((stalkRegularIntegrallyClosedIff k K X₀ M₀ x).1.mp hreg)) z hz)
  obtain ⟨d₀, hd₀⟩ :=
    Desingularization.SemistableReduction.SingularLocusIdeals.normalizedBlowupChartEqAdjoinPow (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.integralClosureAxioms k) hNF (_root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) S hch hSf hSs
  have hI₀e : I₀ ≤ e.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    exact he
  have hrad : I₀.ideal ⟨U, hU⟩ ≤ (e.ideal ⟨U, hU⟩).radical := by
    simpa only [Scheme.IdealSheafData.radical_ideal] using Scheme.IdealSheafData.le_def.1 hI₀e ⟨U, hU⟩
  have : IsNoetherianRing Γ(X₀, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have hecd := mul_mem_image_of_mem_span_pow_of_pow_le (B := _root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) (SectionSubalgebras.sectionsToField M₀ U hη) (fun a ha => (SectionSubalgebras.mem_sectionsSubalgebra M₀).1 ha)
    _ _ hcsp hn hs₀
  exact ⟨⟨⟨⟨U, hU⟩, hη, c, S, s₀ + n, d₀, hcf, hcs, hcg, exists_ne_zero_mem_of_genericPoint_not_mem_support M₀ I₀ hgen hη hcg, hSf, hSs, hSg,
    fun s hs => hs₀ s (by omega), hd₀⟩, hecd⟩, hy⟩

theorem exists_uniform_bounds_chartWithIdealBound {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {I₀ e : X₀.IdealSheafData} [CompactSpace X₀]
    (hch : ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealBoundCharts.ChartWithIdealBound M₀ J I₀ e, y ∈ (ch.U : X₀.Opens)) :
    ∃ s d : ℕ, 0 < d ∧ ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealBoundCharts.ChartWithIdealBound M₀ J I₀ e, y ∈ (ch.U : X₀.Opens) ∧ ch.s₀ ≤ s ∧ ch.d₀ ≤ d := by
  choose ch hy using hch
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X₀ => (((ch x).U : X₀.Opens) : Set X₀))
    (fun x => ((ch x).U : X₀.Opens).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hy y⟩)
  refine ⟨t.sup fun x => (ch x).s₀, max 1 (t.sup fun x => (ch x).d₀),
    Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun y => ?_⟩
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨ch i, hyi, Finset.le_sup (f := fun x => (ch x).s₀) hi,
    le_max_of_le_right (Finset.le_sup (f := fun x => (ch x).d₀) hi)⟩

end Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts

namespace Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts
open Desingularization.SemistableReduction.RegularSncBlowups Desingularization.SemistableReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u
open IntegralClosureBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] [QuasiSeparatedSpace X₀] {M₀ : FunctionFieldModel X₀ k K} {hNF : NormalizationFinite k}
  {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {I₀ e : X₀.IdealSheafData}

theorem one_mem_spanIn_productGenerators_of_not_mem_support [Desingularization.PerfectBaseField k] (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks)
    (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hone : ∀ R ∈ (Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R)
    (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀) (s d : ℕ) {y : X₀} (hy : y ∈ (ch.U : X₀.Opens))
    (hy0 : y ∉ I₀.support) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra y) (ch.generatorProducts s d) := by
  have hreg : IsRegularLocalRing (X₀.presheaf.stalk y) := by_contra fun hn => hy0 (hnr y hn)
  have hic : IsIntegrallyClosed (M₀.stalkSubalgebra y) := isIntegrallyClosed_of_isRegular k K X₀ M₀ y ((stalkRegularIntegrallyClosedIff k K X₀ M₀ y).1.mp hreg)
  have hnorm : _root_.Desingularization.LogRegularModels.normalization (M₀.stalkSubalgebra y) = M₀.stalkSubalgebra y :=
    le_antisymm (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.normalization_le le_rfl (Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Normalization.spansFractionField_stalkSubalgebra M₀ y) hic)) (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _)
  have hloc := isLocalRing_stalkSubalgebra k K X₀ M₀ y
  obtain ⟨x', hx'⟩ := Normalization.exists_stalkSubalgebra_eq_of_mem_normalization M₀ hNF (M₀.stalkSubalgebra y) ⟨M₀.stalkSubalgebra y, ⟨y, rfl⟩, by rw [hnorm]; exact hloc, Domination.dominates_refl _⟩
  have hfx : Normalization.fromNormalization X₀ x' = y := by
    have h := Normalization.dominates_normalizationModel M₀ hNF x'
    rw [hx'] at h
    exact (dominationDeterminesPoint k K X₀ M₀ (M₀.stalkSubalgebra y) y _ hloc (Domination.dominates_refl _) h).symm
  have hdom : _root_.Desingularization.LogRegularModels.Dominates ((Normalization.normalizationModel M₀ hNF).stalkSubalgebra x') (M₀.stalkSubalgebra y) := by rw [← hfx]; exact Normalization.dominates_normalizationModel M₀ hNF x'
  have h1 := powMulIntegralClosurePowIdeal_stalk_eq_spanIn hBg hV ch s d x' (hfx ▸ hy)
  rw [hx'] at h1
  rw [← h1]
  have hP1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) (M₀.stalkSubalgebra y) := by
    rw [← hx']
    exact Domination.one_mem_pullback_of_one_mem M₀ (Normalization.normalizationModel M₀ hNF) (M₀.idealOfIdealSheaf I₀) hdom (Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M₀ hy0)
  have hJ1 : (1 : K) ∈ J (M₀.stalkSubalgebra y) := hone _ ⟨x', hx'⟩ hP1
  have hpow : ∀ (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ), (1 : K) ∈ I (M₀.stalkSubalgebra y) → (1 : K) ∈ powIdeal I n (M₀.stalkSubalgebra y) := by
    intro I n h
    have := Submodule.pow_mem_pow (Submodule.span (M₀.stalkSubalgebra y) (I (M₀.stalkSubalgebra y))) (Submodule.subset_span h) n
    rwa [one_pow] at this
  refine Submodule.subset_span ⟨1, hpow _ s hP1, 1, ?_, (one_mul 1).symm⟩
  exact (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span (hpow J d hJ1))

theorem productGenerators_subset_image_ideal [Desingularization.PerfectBaseField k] (ch : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealBoundCharts.ChartWithIdealBound M₀ J I₀ e) {s d : ℕ} (hs : ch.s₀ ≤ s) :
    ch.toGeneratorChart.generatorProducts s d ⊆ SectionSubalgebras.sectionsToField M₀ (ch.U : X₀.Opens) ch.hη '' (e.ideal ch.U : Set Γ(X₀, (ch.U : X₀.Opens))) := by
  rintro f ⟨x, hx, h, hh, rfl⟩
  exact ch.ecd s hs x hx h (integralClosurePowSpan_subset_normalization ch.toGeneratorChart d hh)

theorem pushforward_pullbackPowMulIntegralClosurePow_le [Desingularization.PerfectBaseField k] (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hMap : _root_.Desingularization.SemistableReduction.RegularSncBlowups.PushforwardIdealEqSpan k) (hIA : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealOfIdealSheafEqSpanSections k)
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks) {s d : ℕ}
    (hJb : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks (powMulIntegralClosurePowIdeal M₀ I₀ J s d))
    (hu : ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealBoundCharts.ChartWithIdealBound M₀ J I₀ e, y ∈ (ch.U : X₀.Opens) ∧ ch.s₀ ≤ s ∧ ch.d₀ ≤ d) :
    (SectionSubalgebras.idealSheafOfCoherentIdeal (Normalization.normalizationModel M₀ hNF) hV hJb).map (Normalization.fromNormalization X₀) ≤ e := by
  rw [Scheme.IdealSheafData.le_def]
  rintro ⟨V, hV'⟩ f hf
  by_cases hη : genericPoint X₀ ∈ V
  · have hpt : ∀ x ∈ V, SectionSubalgebras.sectionsToField M₀ V hη f ∈
        _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) (SectionSubalgebras.sectionsToField M₀ V hη '' (e.ideal ⟨V, hV'⟩ : Set Γ(X₀, V))) := by
      intro x hx
      have h1 : SectionSubalgebras.sectionsToField M₀ V hη f ∈ M₀.idealOfIdealSheaf ((SectionSubalgebras.idealSheafOfCoherentIdeal (Normalization.normalizationModel M₀ hNF) hV hJb).map (Normalization.fromNormalization X₀))
          (M₀.stalkSubalgebra x) := by
        rw [hIA X₀ M₀ _ ⟨V, hV'⟩ hη x hx]; exact Submodule.subset_span ⟨f, hf, rfl⟩
      obtain ⟨ch, hxc, hs, -⟩ := hu x
      rw [idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch.toGeneratorChart hs hxc] at h1
      rw [← hIA X₀ M₀ e ⟨V, hV'⟩ hη x hx, hIA X₀ M₀ e ch.U ch.hη x hxc]
      exact Submodule.span_mono (productGenerators_subset_image_ideal ch hs) h1
    have hA : SectionSubalgebras.sectionsToField M₀ V hη f ∈
        _root_.Desingularization.LogRegularModels.spanIn (SectionSubalgebras.sectionsSubalgebra M₀ V hη) (SectionSubalgebras.sectionsToField M₀ V hη '' (e.ideal ⟨V, hV'⟩ : Set Γ(X₀, V))) := by
      refine (ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R hR => ?_
      obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hV' hη hR
      exact hpt x hx
    obtain ⟨g, hg, hgf⟩ := exists_mem_ideal_eq_of_mem_span_image (SectionSubalgebras.sectionsToField M₀ V hη) (fun a ha => (SectionSubalgebras.mem_sectionsSubalgebra M₀).1 ha) _ hA
    rwa [SectionSubalgebras.sectionsToField_injective M₀ V hη hgf] at hg
  · have hV0 : V = ⊥ := eq_bot_iff.2 fun x hx => (hη (SectionSubalgebras.genericPoint_mem hx)).elim
    subst hV0
    rw [Subsingleton.elim f 0]
    exact Ideal.zero_mem _

end Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts

namespace Desingularization.SemistableReduction.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

open IdealBoundCharts IntegralClosureBlowup in
theorem _root_.Desingularization.LogResolution.SingleBlowupResolution.exists_blowup_le_of_normalizedBlowup_isRegular (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hCore : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k) (hCond : ConductorContainsPow k) (hRed : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupChartLocalToGlobal k)
    (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hMap : PushforwardIdealEqSpan k) (hIA : IdealOfIdealSheafEqSpanSections k) {K : Type u} [Field K] [Algebra k K] {X₀ : Scheme.{u}}
    [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : FunctionFieldModel X₀ k K) (hNF : NormalizationFinite k) (I₀ e : X₀.IdealSheafData)
    (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hgen : genericPoint X₀ ∉ I₀.support) (he : (e.support : Set X₀) ⊆ I₀.support) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks J)
    (hreg : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsRegularLocalRing R')
    (hPr : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R')
    (hone : ∀ R ∈ (Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R) :
    ∃ (a : X₀.IdealSheafData) (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (π : W ⟶ X₀),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ a ≤ e ∧ (a.support : Set X₀) ⊆ I₀.support ∧ IsCompatible M₀ M' π ∧
      (∀ w, M'.stalkSubalgebra w ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J) ∧ (∀ w, _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧ IsIso (π ∣_ supportCompl I₀) := by
  have := M₀.qc
  have := M₀.ft
  have hN : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian M₀.s
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace M₀.s
  have hchG := _root_.Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts.exists_chartWithIdealBound_mem M₀ hNF hIA hCond I₀ e hnr hgen he J hJ
  have hch : ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀, y ∈ (ch.U : X₀.Opens) := fun y =>
    let ⟨ch, h⟩ := hchG y; ⟨ch.toGeneratorChart, h⟩
  obtain ⟨s, d, hd0, hu⟩ := _root_.Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts.exists_uniform_bounds_chartWithIdealBound M₀ hchG
  have hJb := isCoherentIdeal_powMulIntegralClosurePowIdeal hV hJ hch s d
  set a := (SectionSubalgebras.idealSheafOfCoherentIdeal (Normalization.normalizationModel M₀ hNF) hV hJb).map (Normalization.fromNormalization X₀) with ha_def
  have h1 : ∀ y, y ∉ I₀.support → (1 : K) ∈ M₀.idealOfIdealSheaf a (M₀.stalkSubalgebra y) := by
    intro y hy
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    rw [idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch.toGeneratorChart hs hyc]
    exact _root_.Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts.one_mem_spanIn_productGenerators_of_not_mem_support hBg hV hnr hone ch.toGeneratorChart s d hyc hy
  have hsupp : ∀ y ∈ a.support, y ∈ I₀.support := fun y hy =>
    by_contra fun hn => notMemSupportOfOneMemIdeal k K X₀ M₀ a y (h1 y hn) hy
  have hle : a ≤ e := _root_.Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts.pushforward_pullbackPowMulIntegralClosurePow_le hBg hMap hIA hV hJb hu
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj a
  have hprop : IsProper (Desingularization.Blowup.blowup.proj a) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hsupp' : (a.support : Set X₀) ≠ Set.univ := fun h =>
    hgen (hsupp _ (by rw [← SetLike.mem_coe, h]; trivial))
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X₀ (Desingularization.Blowup.blowup a) (Desingularization.Blowup.blowup.proj a) a hf hsupp'
  have := hint
  have := hiso
  have hDU := dominationDeterminesPoint k
  have hPL := isLocalRing_stalkSubalgebra k
  have hnbl : ∀ w, (ModelsOfBirational.modelOfBirational M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0).stalkSubalgebra w ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J := by
    intro w
    obtain ⟨R, ⟨y, rfl⟩, j, hj, hj0, hT, -⟩ := ModelsOfBirational.space_modelOfBirational_subset_blowup M₀ _ U0 hU0 hDU hPL a hf ⟨w, rfl⟩
    obtain ⟨ch, hyc, hs, hd⟩ := hu y
    exact mem_normalizedBlowup_of_mem_spec_adjoin_div hRed hCore hV hPr ch.toGeneratorChart hs hd hd0 hyc (idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch.toGeneratorChart hs hyc) hj hj0 hT
  refine ⟨a, Desingularization.Blowup.blowup a, hint, ModelsOfBirational.modelOfBirational M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0, Desingularization.Blowup.blowup.proj a,
    hf, hle, fun y hy => hsupp y hy, ModelsOfBirational.compat_modelOfBirational M₀ _ U0 hU0, hnbl, ModelsOfBirational.dominates_modelOfBirational M₀ _ U0 hU0, fun w => ?_, hprop,
    ModelsOfBirational.isIso_restrict_of_one_mem M₀ _ hDU hPL a hf (supportCompl I₀) (fun x hx => h1 x hx)⟩
  exact (stalkRegularIntegrallyClosedIff k K _ _ w).1.mpr (hreg _ (hnbl w))

theorem _root_.Desingularization.LogResolution.SingleBlowupResolution.exists_blowup_le_of_toricResolution (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hE : ∀ n, Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n)
    (hTR : BallPresentations.ToricResolution k) {K : Type u} [Field K] [Algebra k K] {X₀ : Scheme.{u}}
    [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : FunctionFieldModel X₀ k K) (hNF : NormalizationFinite k) (n : ℕ)
    (htr : Algebra.trdeg k K ≤ n) (I₀ e : X₀.IdealSheafData)
    (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hgen : genericPoint X₀ ∉ I₀.support) (he : (e.support : Set X₀) ⊆ I₀.support) :
    ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks J ∧
      (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsRegularLocalRing R') ∧
      (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R') ∧
      (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R') ∧
      (∀ R ∈ (Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R) ∧
      ∃ (a : X₀.IdealSheafData) (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (π : W ⟶ X₀),
        Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ a ≤ e ∧ (a.support : Set X₀) ⊆ I₀.support ∧ IsCompatible M₀ M' π ∧
        (∀ w, M'.stalkSubalgebra w ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J) ∧ (∀ w, _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) ∧
        (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧ IsIso (π ∣_ supportCompl I₀) := by
  obtain ⟨J, hV, hJ, hreg, hsnc, hPr, hone⟩ :=
    existsNormalizedBlowupRegularSnc_of_localRefinement k n (Desingularization.SemistableReduction.SchemeModels.initialFrameTrivialChainProperty_of_localRefinementUpToDim k n (hE n)) hTR K X₀ M₀ hNF I₀ htr hnr hgen
  exact ⟨J, hV, hJ, hreg, hsnc, hPr, hone, _root_.Desingularization.LogResolution.SingleBlowupResolution.exists_blowup_le_of_normalizedBlowup_isRegular k (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.specBlowupChartMemNormalizedChart k) (conductorContainsPow k) (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.blowupChartLocalToGlobal k)
    (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powMulIntegralClosurePowEqSpan k) (pushforwardIdealEqSpan_of_idealEqSpan k (ideal_eq_span_affineSections k)) (ideal_eq_span_affineSections k) M₀ hNF I₀ e hnr hgen he J hV hJ hreg hPr hone⟩

end Desingularization.SemistableReduction.RegularSncBlowups

