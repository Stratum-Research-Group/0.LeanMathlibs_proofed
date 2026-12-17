import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.GaussPointPrincipalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenSubspace_self {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have h1 : R ∈ ⋃ A ∈ s, Desingularization.LogRegularModels.spec A := hWs ▸ hR
  simp only [Set.mem_iUnion] at h1
  obtain ⟨A, hA, hRA⟩ := h1
  refine ⟨A, hs A hA, hRA, fun R' hR' => ?_⟩
  rw [hWs]; exact Set.mem_biUnion hA hR'

noncomputable def trivialPresentation (k K : Type u) [Field k] [Field K] [Algebra k K] : LocalPresentation k K where
  N := 0
  τ := (Algebra.ofId K (MvPowerSeries (Fin 0) K)).restrictScalars k
  id0 := by intro f; simp [MvPowerSeries.algebraMap_apply]
  T := 0
  ε := Fin.elim0
  expand_radius := by simp

theorem trivialPresentation_expand (f : K) : (trivialPresentation k K).τ f = C f := by
  show algebraMap K (MvPowerSeries (Fin 0) K) f = C f
  rw [MvPowerSeries.algebraMap_apply]; rfl

theorem preservesCoeffs_trivialPresentation {S : Set K} (h0 : (0 : K) ∈ S) : PreservesCoeffs (trivialPresentation k K).τ S := by
  intro f hf d
  rw [trivialPresentation_expand, MvPowerSeries.coeff_C]
  split_ifs <;> assumption

theorem mapsToUnitMultiple_trivialPresentation (S : Subalgebra k K) (m : K) : MapsToUnitMultiple (S : Set K) (trivialPresentation k K).τ m := by
  refine ⟨1, fun d => ?_, by simp, by rw [trivialPresentation_expand, mul_one]⟩
  rw [MvPowerSeries.coeff_one]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem preservesChart_trivialPresentation {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) : C.PreservesChart (trivialPresentation k K).τ :=
  ⟨preservesCoeffs_trivialPresentation C.R.zero_mem, fun _ => mapsToUnitMultiple_trivialPresentation _ _⟩

theorem gaussNorm_trivialPresentation_expand (w : Desingularization.LogRegularModels.SeminormPoint k K) (f : K) : Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((trivialPresentation k K).τ f) = w.v f := by
  have hd : ∀ d : Fin 0 →₀ ℕ, d = 0 := fun d => Subsingleton.elim _ _
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
  rw [trivialPresentation_expand]
  show (⨆ d : Fin 0 →₀ ℕ, w.v (coeff d (C f : MvPowerSeries (Fin 0) K))) = w.v f
  have : ∀ d : Fin 0 →₀ ℕ, w.v (coeff d (C f : MvPowerSeries (Fin 0) K)) = w.v f := by
    intro d; rw [hd d, MvPowerSeries.coeff_zero_C]
  simp only [this, ciSup_const]

theorem mem_spanIn_singleton {R : Subalgebra k K} {b x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {b} ↔ ∃ r ∈ R, r * b = x := by
  unfold Desingularization.LogRegularModels.spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radical_singleton_subset_of_mem {R : Subalgebra k K} {a b : K} (h : a ∈ Desingularization.LogRegularModels.radical R {b}) : Desingularization.LogRegularModels.radical R {a} ⊆ Desingularization.LogRegularModels.radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨-, m, hm⟩ := h
  rw [mem_spanIn_singleton] at hn hm
  obtain ⟨r, hr, hra⟩ := hn
  obtain ⟨s, hs, hsb⟩ := hm
  refine ⟨hf, n * m, mem_spanIn_singleton.2 ⟨r ^ m * s, R.mul_mem (R.pow_mem hr m) hs, ?_⟩⟩
  rw [pow_mul, ← hra, mul_pow, ← hsb]; ring

theorem spanIn_singleton_subset_radical {R : Subalgebra k K} {a : K} (ha : a ∈ R) : Desingularization.LogRegularModels.spanIn R {a} ⊆ Desingularization.LogRegularModels.radical R {a} := by
  intro f hf
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hf
  exact ⟨R.mul_mem hr ha, 1, by rw [pow_one]; exact hf⟩

theorem radical_spanIn (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.radical R X := by
  simp only [Desingularization.LogRegularModels.radical, IdealSheaves.spanIn_spanIn_of_le le_rfl]

theorem exists_mem_left_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb; exact ⟨a, by simp [ha], h⟩

theorem le_of_mem_spec_of_hasCenter (hB : SubalgebraSpectrumProperties k) {O R R' : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hR : R ∈ Desingularization.LogRegularModels.spec O) (hw : w.HasCenter R)
    (hw' : w.HasCenter R') (hO : O ≤ R') : R ≤ R' := by
  obtain ⟨-, -, hloc⟩ := hB.spec_iff.1 hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc x hx
  have hbR : (b : K) ∈ R := hbu.1
  have hnot : ¬ w.v b < 1 := fun h => ((hw.2 b hbR).2.1 h) hbu
  have hbu' : Desingularization.LogRegularModels.IsUnitIn R' b := by
    by_contra h; exact hnot ((hw'.2 b (hO hb)).2.2 h)
  rw [div_eq_mul_inv]; exact R'.mul_mem (hO ha) hbu'.2.2

theorem dominates_of_le_of_hasCenter {R z : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hle : R ≤ z) (hw : w.HasCenter R) (hw' : w.HasCenter z) :
    Desingularization.LogRegularModels.Dominates z R := by
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => ?_⟩⟩
  have h1 : w.v f < 1 := (hw.2 f hf.1).2.2 hf.2
  exact ((hw'.2 f (hle hf.1)).2.1 h1) hu

theorem le_of_mem_spec_normalizedBlowupChart (hB : SubalgebraSpectrumProperties k) {R z : Subalgebra k K} {T : Set K} {j : K} (hz : z ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R T j)) : R ≤ z := by
  have h1 : normalizedBlowupChart R T j ≤ z := (hB.spec_iff.1 hz).2.1
  intro x hx
  apply h1
  apply Algebra.subset_adjoin
  show IsIntegral _ x
  have hx' : x ∈ Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' T) := Algebra.subset_adjoin (Or.inl hx)
  exact isIntegral_algebraMap (R := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' T)) (x := ⟨x, hx'⟩)

theorem pullback_eq_spanIn_of_dominates (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R₁ R : Subalgebra k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hR₁ : R₁ ∈ X) (hR : IsLocalSubalgebra R) (hd : Desingularization.LogRegularModels.Dominates R R₁) {g : K} (hg : J R₁ = Desingularization.LogRegularModels.spanIn R₁ {g}) :
    Desingularization.LogRegularModels.pullback X J R = Desingularization.LogRegularModels.spanIn R {g} := by
  rw [hI.pull_at hX hR₁ hR hd, hg, IdealSheaves.spanIn_spanIn_of_le hd.1]

theorem isPrincipalAt_pullback_of_dominates (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R₁ R z : Subalgebra k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hR₁ : R₁ ∈ X) (hR : IsLocalSubalgebra R) (hz : IsLocalSubalgebra z) (h1 : Desingularization.LogRegularModels.Dominates R R₁) (h2 : Desingularization.LogRegularModels.Dominates z R)
    (hP : IsPrincipalAt (Desingularization.LogRegularModels.pullback X J) R) : IsPrincipalAt (Desingularization.LogRegularModels.pullback X J) z := by
  obtain ⟨g, hg⟩ := hP
  refine ⟨g, ?_⟩
  rw [hI.pull_at hX hR₁ hz (IdealSheaves.dominates_trans h2 h1), ← IdealSheaves.spanIn_spanIn_of_le h2.1, ← hI.pull_at hX hR₁ hR h1, hg,
    IdealSheaves.spanIn_spanIn_of_le h2.1]

theorem radical_singleton_eq_radical_prod_monomialCoord (hRS : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (C' : LogCoordinateSystem η) {p : K} (hp : p ∈ C'.R) (hp0 : p ≠ 0)
    (hmon : ∀ m ∈ C'.R, m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) C'.R ↔ C'.IsMonomial m) :
    Desingularization.LogRegularModels.radical C'.R {p} = Desingularization.LogRegularModels.radical C'.R {∏ i, C'.x i} := by
  obtain ⟨hxn, hmon', -⟩ := hRS.mon C'
  have hx : ∏ i, C'.x i ∈ C'.R := prod_mem (fun i _ => (hxn i).1)
  have hx0 : ∏ i, C'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C'.x_ne i
  apply Set.Subset.antisymm
  · have h1 : ∏ i, C'.x i ∈ Desingularization.LogRegularModels.monomials (principalIdeal (∏ i, C'.x i)) C'.R := ⟨hx, hx0, spanIn_singleton_subset_radical hx⟩
    have h2 := (hmon _ hx).2 ((hmon' _ hx).2 h1)
    exact radical_singleton_subset_of_mem (h2.2.2 (Submodule.subset_span rfl))
  · have h1 : p ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) C'.R := ⟨hp, hp0, spanIn_singleton_subset_radical hp⟩
    have h2 := (hmon' _ hp).1 ((hmon _ hp).1 h1)
    exact radical_singleton_subset_of_mem (h2.2.2 (Submodule.subset_span rfl))

end Desingularization.SemistableReduction.SingularLocusIdeals.GaussPointPrincipalization
