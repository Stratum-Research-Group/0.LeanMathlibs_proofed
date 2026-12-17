import Foliation.Curves.GlobalStep.VeryGoodPointStatements
import Foliation.Curves.GlobalStep.CompactUnionStructureStatements
import Foliation.Curves.GlobalStep.BoundaryValuationSpace
import Foliation.Curves.GlobalStep.SeeingFunctions

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem spanIn_subset_nonUnits {R R' : Subalgebra k K} (hR' : IsLocalSubalgebra R') (h : R ≤ R') {S : Set K} (hS : S ⊆ nonUnits R') :
    spanIn R S ⊆ nonUnits R' := by
  intro x hx
  have hx' : x ∈ spanIn R' S := by
    rw [← FrameOfVariety.spanIn_spanIn_of_le h]; exact Submodule.subset_span hx
  rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hR']
  exact Submodule.span_mono hS hx'

theorem one_mem_of_mem_of_isUnitIn {R : Subalgebra k K} {I : Set K} (hI : spanIn R I = I) {f : K} (hf : f ∈ I)
    (hu : IsUnitIn R f) : (1 : K) ∈ I := by
  rw [← hI]
  have h2 : (⟨f⁻¹, hu.2.2⟩ : R) • f ∈ Submodule.span R I := Submodule.smul_mem _ _ (Submodule.subset_span hf)
  have h3 : (⟨f⁻¹, hu.2.2⟩ : R) • f = 1 := by
    rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hu.2.1
  rw [h3] at h2
  exact h2

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {f : K} (hu : IsUnitIn R f) (n : ℕ) : IsUnitIn R (f ^ n) :=
  ⟨R.pow_mem hu.1 n, pow_ne_zero n hu.2.1, by rw [← inv_pow]; exact R.pow_mem hu.2.2 n⟩

theorem centre_le_of_le {X : Model k K} (hX : IsNormalVariety X) {R R' R₀ R₀' : Subalgebra k K} (hRR' : R ≤ R')
    (hR'l : IsLocalSubalgebra R') (hd : Dominates R R₀) (hd' : Dominates R' R₀') (h₀ : R₀ ∈ X) (h₀' : R₀' ∈ X) :
    R₀ ≤ R₀' := by
  obtain ⟨A, hA, hR₀A, hAX⟩ := (ChartProperties.normalVarietyProperties k).pt hX h₀
  have hAR₀ : A ≤ R₀ := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR₀A).2.1
  obtain ⟨R'', ⟨hR''A, hd''⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hR'l (le_trans hAR₀ (le_trans hd.1 hRR'))
  have hR''X : R'' ∈ X := hAX hR''A
  have heq : R'' = R₀' := (ChartProperties.normalVarietyProperties k).dom_eq hX hR''X h₀' hR'l hd'' hd'
  subst heq
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR₀A).2.2 x hx
  have hA'' : A ≤ R'' := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR''A).2.1
  have hbu' : IsUnitIn R'' b := by
    by_contra hn
    have : b ∈ nonUnits R' := hd''.2 ⟨hA'' hb, hn⟩
    exact this.2 ⟨hRR' (hd.1 hbu.1), hbu.2.1, hRR' (hd.1 hbu.2.2)⟩
  rw [div_eq_mul_inv]
  exact R''.mul_mem (hA'' ha) hbu'.2.2

theorem over_of_isPrincipalizingBlowupModel' {D : Derivation k K K} {X W : Model k K} (hX : IsNormalVariety X) (hW : IsPrincipalizingBlowupModel D X W) : LiesOver W X := by
  obtain ⟨J, hJ, -, rfl, -⟩ := hW
  exact ((ChartProperties.normalizedBlowupChartDescription k).var hX hJ).2.1.1

def vgLocus (D : Derivation k K K) (X W : Model k K) : Model k K := {y | IsVeryGood D X W y}

def vgLocusUnionComplClosure (D : Derivation k K K) (X W : Model k K) (ξ : Subalgebra k K) : Model k K :=
  {R | IsVeryGood D X W R ∨ (R ∈ W ∧ ¬ R ≤ ξ)}

def badLocusIdeal (D : Derivation k K K) (X W : Model k K) (ξ : Subalgebra k K) : IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ vgLocusUnionComplClosure D X W ξ → f ∈ nonUnits R'}

theorem isOpenIn_vgLocusUnionComplClosure {D : Derivation k K K} {X W : Model k K} (hW : IsNormalVariety W) (hVG : IsOpenSubspace (vgLocus D X W) W)
    {ξ : Subalgebra k K} (hξ : ξ ∈ W) : IsOpenSubspace (vgLocusUnionComplClosure D X W ξ) W := by
  refine ⟨?_, ?_⟩
  · rintro R (h | h)
    · exact h.1
    · exact h.1
  · rintro R (h | h)
    · obtain ⟨A, hA, hRA, hAV⟩ := hVG.2 R h
      exact ⟨A, hA, hRA, fun R' hR' => Or.inl (hAV hR')⟩
    · by_cases htop : ξ = ⊤
      · exact absurd (by rw [htop]; exact le_top) h.2
      · obtain ⟨-, hop⟩ := (ChartProperties.idealSheafAxioms k).closure hW hξ htop
        obtain ⟨A, hA, hRA, hAV⟩ := hop.2 R h
        exact ⟨A, hA, hRA, fun R' hR' => Or.inr (hAV hR')⟩

section beta
variable {D : Derivation k K K} {X W : Model k K} {ξ : Subalgebra k K}

theorem isCoherentIdeal_badLocusIdeal_and_one_mem_iff (hW : IsNormalVariety W) (hVG : IsOpenSubspace (vgLocus D X W) W) (hξ : ξ ∈ W) (hξV : IsVeryGood D X W ξ) :
    IsCoherentIdeal W (badLocusIdeal D X W ξ) ∧ ∀ R ∈ W, ((1 : K) ∈ badLocusIdeal D X W ξ R ↔ R ∈ vgLocusUnionComplClosure D X W ξ) := by
  have h := (ChartProperties.idealSheafAxioms k).compl hW (isOpenIn_vgLocusUnionComplClosure hW hVG hξ) ⟨ξ, Or.inl hξV⟩
  exact ⟨h.1, h.2.1⟩

theorem rad_badLocusIdeal (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W (badLocusIdeal D X W ξ)) :
    ∀ R ∈ W, radical R (badLocusIdeal D X W ξ R) = badLocusIdeal D X W ξ R := by
  intro R hR
  have hsp : spanIn R (badLocusIdeal D X W ξ R) = badLocusIdeal D X W ξ R := Seeing.spanIn_isCoherentIdeal_eq hW hβ hR
  ext f; constructor
  · rintro ⟨hfR, n, hn⟩
    rw [hsp] at hn
    refine ⟨hfR, fun R' hR' hRR' hnot => ?_⟩
    have h1 := hn.2 R' hR' hRR' hnot
    exact ⟨hRR' hfR, fun hu => h1.2 (isUnitIn_pow hu n)⟩
  · intro hf
    exact ⟨hf.1, 1, by rw [pow_one, hsp]; exact hf⟩

theorem isVeryGood_of_one_mem_badLocusIdeal (hW : IsNormalVariety W) (hVG : IsOpenSubspace (vgLocus D X W) W) (hξ : ξ ∈ W) (hξV : IsVeryGood D X W ξ)
    {R : Subalgebra k K} (hR : R ∈ W) (hRξ : R ≤ ξ) (h1 : (1 : K) ∈ badLocusIdeal D X W ξ R) : IsVeryGood D X W R := by
  rcases ((isCoherentIdeal_badLocusIdeal_and_one_mem_iff hW hVG hξ hξV).2 R hR).1 h1 with h | h
  · exact h
  · exact absurd hRξ h.2

theorem badLocusIdeal_isCosupportedIn_pull_nonGoodLocusIdeal (hX : HasCoherentNonGoodLocus D X) (hWm : IsPrincipalizingBlowupModel D X W) (hW : IsNormalVariety W) :
    IsCosupportedIn W (badLocusIdeal D X W ξ) (pullback X (nonGoodLocusIdeal D X)) := by
  have hWX : LiesOver W X := over_of_isPrincipalizingBlowupModel' hX.1 hWm
  have hP : IsCoherentIdeal W (pullback X (nonGoodLocusIdeal D X)) := ((ChartProperties.idealSheafAxioms k).pull_idl hX.1 (FrameOfVariety.isOpenIn_self hW) hWX hX.2.1).1
  intro R hR f hf
  have hfR : f ∈ R := FrameOfVariety.isCoherentIdeal_subset hW hP hR hf
  refine ⟨hfR, 1, ?_⟩
  rw [pow_one]
  refine Submodule.subset_span ⟨hfR, fun R' hR' hRR' hnot => ?_⟩
  obtain ⟨R₀', hR₀', hd'⟩ := hWX R' hR'
  have hnlc : ¬ InLogCanonicalLocus k D R₀' := fun hlc => hnot (Or.inl ⟨hR', R₀', hR₀', hd', Or.inl hlc⟩)
  have hR'l : IsLocalSubalgebra R' := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW hR'
  refine spanIn_subset_nonUnits hR'l hRR' ?_ hf
  rintro g ⟨R₀, hR₀, hd, hg⟩
  have hle : R₀ ≤ R₀' := centre_le_of_le hX.1 hRR' hR'l hd hd' hR₀ hR₀'
  exact hd'.2 (hg.2 R₀' hR₀' hle hnlc)

theorem isFrame_badLocusIdeal (hX : HasCoherentNonGoodLocus D X) (hWm : IsPrincipalizingBlowupModel D X W) (hW : IsNormalVariety W) (hVG : IsOpenSubspace (vgLocus D X W) W)
    (hξ : ξ ∈ W) (hξV : IsVeryGood D X W ξ) : IsFrame D X W (badLocusIdeal D X W ξ) :=
  ⟨hWm, (isCoherentIdeal_badLocusIdeal_and_one_mem_iff hW hVG hξ hξV).1, badLocusIdeal_isCosupportedIn_pull_nonGoodLocusIdeal hX hWm hW, rad_badLocusIdeal hW (isCoherentIdeal_badLocusIdeal_and_one_mem_iff hW hVG hξ hξV).1⟩

end beta

end

end Foliation.Curves.GlobalStep
