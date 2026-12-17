import Desingularization.SemistableReduction.SncBlowups.NormalizationOfResidueImage
namespace Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem mul_mem_spanIn {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {S : Set L} {a y : L} (ha : a ∈ R)
    (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) : a * y ∈ Desingularization.LogRegularModels.spanIn R S :=
  Submodule.smul_mem (Submodule.span R S) (⟨a, ha⟩ : R) hy

theorem exists_apply_mem_spanIn_of_mem_spanIn {R : Subalgebra k K} {R' : Subalgebra k K'} (hRξ : R ≤ ξ) (hRR' : residueImage ρ R ≤ R')
    {S : Set K} (hS : S ⊆ ξ) {T : Set K'} (hT : residueImageSet ρ S ⊆ Desingularization.LogRegularModels.spanIn R' T) {x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ Desingularization.LogRegularModels.spanIn R' T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, hT ⟨⟨x, hS hx⟩, hx, rfl⟩⟩
  | zero => exact ⟨ξ.zero_mem, by
      have : ρ ⟨0, ξ.zero_mem⟩ = 0 := map_zero ρ
      rw [this]; exact (Submodule.span R' T).zero_mem⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨hx, hx'⟩ := ihx
    obtain ⟨hy, hy'⟩ := ihy
    refine ⟨ξ.add_mem hx hy, ?_⟩
    have : ρ ⟨x + y, ξ.add_mem hx hy⟩ = ρ ⟨x, hx⟩ + ρ ⟨y, hy⟩ := by rw [← map_add]; rfl
    rw [this]; exact (Submodule.span R' T).add_mem hx' hy'
  | smul r x _ ih =>
    obtain ⟨hx, hx'⟩ := ih
    have hr : (r : K) ∈ ξ := hRξ r.2
    refine ⟨ξ.mul_mem hr hx, ?_⟩
    have : ρ ⟨(r : K) * x, ξ.mul_mem hr hx⟩ = ρ ⟨(r : K), hr⟩ * ρ ⟨x, hx⟩ := by rw [← map_mul]; rfl
    show ρ ⟨(r : K) * x, ξ.mul_mem hr hx⟩ ∈ Desingularization.LogRegularModels.spanIn R' T
    rw [this]
    exact mul_mem_spanIn (hRR' (apply_mem_residueImage (⟨(r : K), hr⟩ : ξ) r.2)) hx'

theorem spanIn_residueImageSet_spanIn {R : Subalgebra k K} {R' : Subalgebra k K'} (hRξ : R ≤ ξ) (hRR' : residueImage ρ R ≤ R')
    {S : Set K} (hS : S ⊆ ξ) : Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (Desingularization.LogRegularModels.spanIn R S)) = Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ S) := by
  apply le_antisymm
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro z ⟨f, hf, rfl⟩
    obtain ⟨h, hz⟩ := exists_apply_mem_spanIn_of_mem_spanIn hRξ hRR' hS (Submodule.subset_span) hf
    exact hz
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe]
    apply Submodule.span_mono
    rintro z ⟨f, hf, rfl⟩
    exact ⟨f, Submodule.subset_span hf, rfl⟩

theorem restrictIdeal_eq_spanIn (hV : NormalVarietyProperties k) (hρ : IsResidueMap ξ ρ) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (J : Desingularization.LogRegularModels.IdealSheaf k K)
    {R' : Subalgebra k K'} {R : Subalgebra k K} (hR' : IsLocalSubalgebra R') (hb : LiesOverPoint X ρ R' R) :
    restrictIdeal X ρ J R' = Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (J R)) := by
  unfold restrictIdeal
  congr 1
  ext z
  constructor
  · rintro ⟨R₀, hb₀, hz⟩
    rw [eq_of_liesOverPoint hV hρ hX hR' hb₀ hb] at hz
    exact hz
  · intro hz
    exact ⟨R, hb, hz⟩

theorem isGeneratedOn_restrictIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : Desingularization.LogRegularModels.Model k K}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : Desingularization.LogRegularModels.IsAffineChart O) (hOX : Desingularization.LogRegularModels.spec O ⊆ X) (hOξ : O ≤ ξ)
    (J : Desingularization.LogRegularModels.IdealSheaf k K) (S : Set K) (hG : IsGeneratedOn O J S) :
    IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (restrictIdeal X ρ J) (residueImageSet ρ S) := by
  refine ⟨?_, fun R' hR' => ?_⟩
  · rintro z ⟨f, hf, rfl⟩
    exact le_normalization hB _ (apply_mem_residueImage f (hG.1 hf))
  · obtain ⟨-, R, hRO, hb⟩ := (mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ R').1 hR'
    have hl := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR').1
    rw [restrictIdeal_eq_spanIn hV hρ hX J hl hb, hG.2 R hRO]
    exact spanIn_residueImageSet_spanIn hb.2.1 hb.2.2.1 (fun x hx => hOξ (hG.1 hx))

theorem isLocalSubalgebra_and_isEssentiallyFiniteType_residueImage (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hρ : IsResidueMap ξ ρ) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hξX : ξ ∈ X) (R : Subalgebra k K) (hR : R ∈ X) (hRξ : R ≤ ξ) :
    IsLocalSubalgebra (residueImage ρ R) ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ (∃ R' ∈ restrictSpace X ρ, LiesOverPoint X ρ R' R) ∧
    (IsNormal (residueImage ρ R) → ∀ R', (R' ∈ restrictSpace X ρ ∧ LiesOverPoint X ρ R' R) ↔ R' = residueImage ρ R) ∧
    ∀ R₁ ∈ X, R ≤ R₁ → R₁ ≤ ξ → residueImage ρ R₁ ∈ Desingularization.LogRegularModels.spec (residueImage ρ R) := by
  have hRl := isLocalSubalgebra_of_mem hV hX hR
  have hl := isLocalSubalgebra_residueImage hρ hRξ hRl
  refine ⟨hl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
    have hAξ : A ≤ ξ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA).trans hRξ
    have hξA := hV.chart_mem hX hAX hξX hAξ
    exact ⟨residueImage ρ A, fg_residueImage hA.1 hAξ, spansFractionField_residueImage hρ hξA, residueImage_mem_spec hρ hRξ hRA⟩
  · obtain ⟨O', hO', hd⟩ := hB.val_ex hl
    have hNO : Desingularization.LogRegularModels.normalization (residueImage ρ R) ≤ O' := normalization_le_of_isValuationSubalgebra hB hO' hd.1
    obtain ⟨R', ⟨hs, hd'⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates (hB.val hO').1 hNO
    have hle : residueImage ρ R ≤ R' := (le_normalization hB _).trans (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hs).2.1
    have hb : LiesOverPoint X ρ R' R := ⟨hR, hRξ, hle, fun x hx =>
      ⟨hle hx.1, fun hu => (hd.2 hx).2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hd'.1 hu)⟩⟩
    exact ⟨R', ⟨R, hb, hs⟩, hb⟩
  · intro hn R'
    constructor
    · rintro ⟨⟨R₀, hb₀, hs₀⟩, hb⟩
      have hR'l := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hs₀).1
      have e := eq_of_liesOverPoint hV hρ hX hR'l hb₀ hb
      subst e
      rw [normalization_eq_self_of_isNormal hB hn] at hs₀
      obtain ⟨_, -, hu⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hR'l hb.2.2.1
      rw [hu R' ⟨hs₀, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl R'⟩, hu _ ⟨Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_self hl, hb.2.2⟩]
    · rintro rfl
      have hb : LiesOverPoint X ρ (residueImage ρ R) R := ⟨hR, hRξ, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl _⟩
      refine ⟨⟨R, hb, ?_⟩, hb⟩
      rw [normalization_eq_self_of_isNormal hB hn]
      exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_self hl
  · intro R₁ hR₁ h1 h2
    exact residueImage_mem_spec hρ h2 ((hV.gen hX hR).2 ⟨hR₁, h1⟩)

end Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties
