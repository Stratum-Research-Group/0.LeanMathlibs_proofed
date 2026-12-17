import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LocallyGeneratedIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.HasGoodCenterAtGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isOpenSubspace_self {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have h1 : R ∈ ⋃ A ∈ s, spec A := hWs ▸ hR
  simp only [Set.mem_iUnion] at h1
  obtain ⟨A, hA, hRA⟩ := h1
  refine ⟨A, hs A hA, hRA, fun R' hR' => ?_⟩
  rw [hWs]; exact Set.mem_biUnion hA hR'

noncomputable def trivialPresentation {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K]
    (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) : LocalPresentation vk K where
  N := 0
  τ := (Algebra.ofId K (MvPowerSeries (Fin 0) K)).restrictScalars k
  id0 := by intro f; simp [MvPowerSeries.algebraMap_apply]
  T := 0
  ε := Fin.elim0
  expansion_radius := by simp
  lev := by
    classical
    obtain ⟨K₀, h⟩ := hlev
    refine ⟨K₀, h, fun f hf d => ?_⟩
    show coeff d (algebraMap K (MvPowerSeries (Fin 0) K) f) ∈ K₀
    rw [MvPowerSeries.algebraMap_apply]
    show coeff d (C f : MvPowerSeries (Fin 0) K) ∈ K₀
    rw [coeff_C]; split_ifs
    · exact hf
    · exact K₀.zero_mem

variable (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀)
include hlev in
theorem trivialPresentation_expansion (f : K) : (trivialPresentation vk K hlev).τ f = C f := by
  show algebraMap K (MvPowerSeries (Fin 0) K) f = C f
  rw [MvPowerSeries.algebraMap_apply]; rfl

theorem mapsCoeffsInto_trivialPresentation {S : Set K} (h0 : (0 : K) ∈ S) : MapsCoeffsInto (trivialPresentation vk K hlev).τ S := by
  intro f hf d
  rw [trivialPresentation_expansion, MvPowerSeries.coeff_C]
  split_ifs <;> assumption

theorem scalesByUnit_trivialPresentation (S : Subalgebra vk.integer K) (m : K) : ScalesByUnit (S : Set K) (trivialPresentation vk K hlev).τ m := by
  refine ⟨1, fun d => ?_, by simp, by rw [trivialPresentation_expansion, mul_one]⟩
  rw [MvPowerSeries.coeff_one]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem preservesCoordinates_trivialPresentation {η : SeminormPoint vk K} (C : FramedSemistableRing η) : C.PreservesCoordinates (trivialPresentation vk K hlev).τ :=
  ⟨mapsCoeffsInto_trivialPresentation hlev C.R.zero_mem, fun _ => scalesByUnit_trivialPresentation hlev _ _, fun _ => scalesByUnit_trivialPresentation hlev _ _⟩

theorem gaussNorm_trivialPresentation_expansion (w : SeminormPoint vk K) (f : K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((trivialPresentation vk K hlev).τ f) = w.v f := by
  have hd : ∀ d : Fin 0 →₀ ℕ, d = 0 := fun d => Subsingleton.elim _ _
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
  rw [trivialPresentation_expansion]
  show (⨆ d : Fin 0 →₀ ℕ, w.v (coeff d (C f : MvPowerSeries (Fin 0) K))) = w.v f
  have : ∀ d : Fin 0 →₀ ℕ, w.v (coeff d (C f : MvPowerSeries (Fin 0) K)) = w.v f := by
    intro d; rw [hd d, MvPowerSeries.coeff_zero_C]
  simp only [this, ciSup_const]

omit hlev
theorem mem_span_singleton {R : Subalgebra vk.integer K} {b x : K} : x ∈ span R {b} ↔ ∃ r ∈ R, r * b = x := by
  unfold span; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radical_singleton_subset_of_mem {R : Subalgebra vk.integer K} {a b : K} (h : a ∈ radical R {b}) : radical R {a} ⊆ radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨-, m, hm⟩ := h
  rw [mem_span_singleton] at hn hm
  obtain ⟨r, hr, hra⟩ := hn
  obtain ⟨s, hs, hsb⟩ := hm
  refine ⟨hf, n * m, mem_span_singleton.2 ⟨r ^ m * s, R.mul_mem (R.pow_mem hr m) hs, ?_⟩⟩
  rw [pow_mul, ← hra, mul_pow, ← hsb]; ring

theorem span_singleton_subset_radical {R : Subalgebra vk.integer K} {a : K} (ha : a ∈ R) : span R {a} ⊆ radical R {a} := by
  intro f hf
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 hf
  exact ⟨R.mul_mem hr ha, 1, by rw [pow_one]; exact hf⟩

theorem radical_span (R : Subalgebra vk.integer K) (X : Set K) : radical R (span R X) = radical R X := by
  simp only [radical, IdealSheaves.span_span_of_le le_rfl]

theorem exists_mem_of_forall₂_of_mem {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb; exact ⟨a, by simp [ha], h⟩

theorem le_of_mem_spec_of_hasCenter (hB : SpecLocalizationProperties vk) {O R R' : Subalgebra vk.integer K} {w : SeminormPoint vk K} (hR : R ∈ spec O) (hw : w.HasCenter R)
    (hw' : w.HasCenter R') (hO : O ≤ R') : R ≤ R' := by
  obtain ⟨-, -, hloc⟩ := hB.spec_iff.1 hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc x hx
  have hbR : (b : K) ∈ R := hbu.1
  have hnot : ¬ w.v b < 1 := fun h => ((hw.2 b hbR).2.1 h) hbu
  have hbu' : IsUnitIn R' b := by
    by_contra h; exact hnot ((hw'.2 b (hO hb)).2.2 h)
  rw [div_eq_mul_inv]; exact R'.mul_mem (hO ha) hbu'.2.2

theorem dominates_of_hasCenter {R z : Subalgebra vk.integer K} {w : SeminormPoint vk K} (hle : R ≤ z) (hw : w.HasCenter R) (hw' : w.HasCenter z) :
    Dominates z R := by
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => ?_⟩⟩
  have h1 : w.v f < 1 := (hw.2 f hf.1).2.2 hf.2
  exact ((hw'.2 f (hle hf.1)).2.1 h1) hu

theorem le_of_mem_spec_normalizedBlowupChart (hB : SpecLocalizationProperties vk) {R z : Subalgebra vk.integer K} {T : Set K} {j : K} (hz : z ∈ spec (normalizedBlowupChart R T j)) : R ≤ z := by
  have h1 : normalizedBlowupChart R T j ≤ z := (hB.spec_iff.1 hz).2.1
  intro x hx
  apply h1
  apply Algebra.subset_adjoin
  show IsIntegral _ x
  have hx' : x ∈ Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' T) := Algebra.subset_adjoin (Or.inl hx)
  exact isIntegral_algebraMap (R := Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' T)) (x := ⟨x, hx'⟩)

theorem pullback_eq_span_singleton_of_dominates (hI : IdealSheafProperties vk) {X : ModelSpace vk K} {J : IdealSheaf vk K} {R₁ R : Subalgebra vk.integer K} (hX : IsSeparatedVariety X)
    (hR₁ : R₁ ∈ X) (hR : IsLocalSubalgebra R) (hd : Dominates R R₁) {g : K} (hg : J R₁ = span R₁ {g}) :
    pullback X J R = span R {g} := by
  rw [hI.pull_at hX hR₁ hR hd, hg, IdealSheaves.span_span_of_le hd.1]

theorem isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties vk) {X : ModelSpace vk K} {J : IdealSheaf vk K} {R₁ R z : Subalgebra vk.integer K} (hX : IsSeparatedVariety X)
    (hR₁ : R₁ ∈ X) (hR : IsLocalSubalgebra R) (hz : IsLocalSubalgebra z) (h1 : Dominates R R₁) (h2 : Dominates z R)
    (hP : IsPrincipalAt (pullback X J) R) : IsPrincipalAt (pullback X J) z := by
  obtain ⟨g, hg⟩ := hP
  refine ⟨g, ?_⟩
  rw [hI.pull_at hX hR₁ hz (IdealSheaves.dominates_trans h2 h1), ← IdealSheaves.span_span_of_le h2.1, ← hI.pull_at hX hR₁ hR h1, hg,
    IdealSheaves.span_span_of_le h2.1]

theorem radical_eq_radical_simplexConstant_mul_prod_frameCoord (hRS : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (C' : FramedSemistableRing η) {p : K} (hp : p ∈ C'.R) (hp0 : p ≠ 0)
    (hmon : ∀ m ∈ C'.R, m ∈ monomials (principalIdeal p) C'.R ↔ C'.IsMonomial m) :
    radical C'.R {p} = radical C'.R {algebraMap k K C'.ϖ * ∏ j, C'.x' j} := by
  obtain ⟨-, hmon', -⟩ := hRS.mon C'
  have hx'm : ∀ j, C'.x' j ∈ C'.R := fun j => by
    have : C'.x' j ∈ nonunitsIn C'.R := by rw [C'.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact this.1
  have hx : algebraMap k K C'.ϖ * ∏ j, C'.x' j ∈ C'.R :=
    C'.R.mul_mem (C'.R.algebraMap_mem (⟨C'.ϖ, C'.ϖlt.le⟩ : vk.integer)) (prod_mem (fun j _ => hx'm j))
  have hx0 : algebraMap k K C'.ϖ * ∏ j, C'.x' j ≠ 0 :=
    mul_ne_zero (by rw [Ne, _root_.map_eq_zero]; exact C'.ϖne) (Finset.prod_ne_zero_iff.2 fun j _ => (C'.x'unit j).2.1)
  apply Set.Subset.antisymm
  · have h1 : algebraMap k K C'.ϖ * ∏ j, C'.x' j ∈ monomials (principalIdeal (algebraMap k K C'.ϖ * ∏ j, C'.x' j)) C'.R :=
      ⟨hx, hx0, span_singleton_subset_radical hx⟩
    have h2 := (hmon _ hx).2 ((hmon' _ hx).2 h1)
    exact radical_singleton_subset_of_mem (h2.2.2 (Submodule.subset_span rfl))
  · have h1 : p ∈ monomials (principalIdeal p) C'.R := ⟨hp, hp0, span_singleton_subset_radical hp⟩
    have h2 := (hmon' _ hp).1 ((hmon _ hp).1 h1)
    exact radical_singleton_subset_of_mem (h2.2.2 (Submodule.subset_span rfl))

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.HasGoodCenterAtGaussPoints
