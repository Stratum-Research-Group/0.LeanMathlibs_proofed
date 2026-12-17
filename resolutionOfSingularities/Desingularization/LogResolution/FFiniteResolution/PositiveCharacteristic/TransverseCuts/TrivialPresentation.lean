import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocallyGeneratedIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.HasLogRegularGaussCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_self {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have h1 : R ∈ ⋃ A ∈ s, spec A := hWs ▸ hR
  simp only [Set.mem_iUnion] at h1
  obtain ⟨A, hA, hRA⟩ := h1
  refine ⟨A, hs A hA, hRA, fun R' hR' => ?_⟩
  rw [hWs]; exact Set.mem_biUnion hA hR'

noncomputable def trivialPresentation (k K : Type u) [Field k] [Field K] [Algebra k K] : LocalPresentation k K where
  N := 0
  τ := (Algebra.ofId K (MvPowerSeries (Fin 0) K)).restrictScalars (⊥ : Subfield k)
  id0 := by intro f; simp [MvPowerSeries.algebraMap_apply]
  T := 0
  ε := Fin.elim0
  apply_radius := by simp

theorem trivialPresentation_τ_apply (f : K) : (trivialPresentation k K).τ f = C f := by
  show algebraMap K (MvPowerSeries (Fin 0) K) f = C f
  rw [MvPowerSeries.algebraMap_apply]; rfl

theorem preserves_expansion_trivialPresentation_of_zero_mem {S : Set K} (h0 : (0 : K) ∈ S) : Preserves (trivialPresentation k K).τ S := by
  intro f hf d
  rw [trivialPresentation_τ_apply, MvPowerSeries.coeff_C]
  split_ifs <;> assumption

theorem isUnitMultiple_expansion_trivialPresentation (S : Subalgebra k K) (m : K) : IsUnitMultiple (S : Set K) (trivialPresentation k K).τ m := by
  refine ⟨1, fun d => ?_, by simp, by rw [trivialPresentation_τ_apply, mul_one]⟩
  rw [MvPowerSeries.coeff_one]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem kept_trivialPresentation {η : SeminormPoint k K} (C : LogRegularLocalRing η) : C.PreservesRingAndMonomials (trivialPresentation k K).τ :=
  ⟨preserves_expansion_trivialPresentation_of_zero_mem C.R.zero_mem, fun _ => isUnitMultiple_expansion_trivialPresentation _ _⟩

theorem gauss_trivialPresentation_apply (w : SeminormPoint k K) (f : K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((trivialPresentation k K).τ f) = w.v f := by
  have hd : ∀ d : Fin 0 →₀ ℕ, d = 0 := fun d => Subsingleton.elim _ _
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  rw [trivialPresentation_τ_apply]
  show (⨆ d : Fin 0 →₀ ℕ, w.v (coeff d (C f : MvPowerSeries (Fin 0) K))) = w.v f
  have : ∀ d : Fin 0 →₀ ℕ, w.v (coeff d (C f : MvPowerSeries (Fin 0) K)) = w.v f := by
    intro d; rw [hd d, MvPowerSeries.coeff_zero_C]
  simp only [this, ciSup_const]

theorem mem_spanIn_singleton {R : Subalgebra k K} {b x : K} : x ∈ spanIn R {b} ↔ ∃ r ∈ R, r * b = x := by
  unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radicalIn_subset_of_mem {R : Subalgebra k K} {a b : K} (h : a ∈ radicalIn R {b}) : radicalIn R {a} ⊆ radicalIn R {b} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨-, m, hm⟩ := h
  rw [mem_spanIn_singleton] at hn hm
  obtain ⟨r, hr, hra⟩ := hn
  obtain ⟨s, hs, hsb⟩ := hm
  refine ⟨hf, n * m, mem_spanIn_singleton.2 ⟨r ^ m * s, R.mul_mem (R.pow_mem hr m) hs, ?_⟩⟩
  rw [pow_mul, ← hra, mul_pow, ← hsb]; ring

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {a : K} (ha : a ∈ R) : spanIn R {a} ⊆ radicalIn R {a} := by
  intro f hf
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hf
  exact ⟨R.mul_mem hr ha, 1, by rw [pow_one]; exact hf⟩

theorem radicalIn_spanIn (R : Subalgebra k K) (X : Set K) : radicalIn R (spanIn R X) = radicalIn R X := by
  simp only [radicalIn, CoherentIdeals.spanIn_spanIn le_rfl]

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb; exact ⟨a, by simp [ha], h⟩

theorem le_of_mem_spec_of_center (hB : SubalgebraSpecProperties k) {O R R' : Subalgebra k K} {w : SeminormPoint k K} (hR : R ∈ spec O) (hw : w.HasCenterOn R)
    (hw' : w.HasCenterOn R') (hO : O ≤ R') : R ≤ R' := by
  obtain ⟨-, -, hloc⟩ := hB.spec_iff.1 hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc x hx
  have hbR : (b : K) ∈ R := hbu.1
  have hnot : ¬ w.v b < 1 := fun h => ((hw.2 b hbR).2.1 h) hbu
  have hbu' : IsUnitIn R' b := by
    by_contra h; exact hnot ((hw'.2 b (hO hb)).2.2 h)
  rw [div_eq_mul_inv]; exact R'.mul_mem (hO ha) hbu'.2.2

theorem dominates_of_le_of_center {R z : Subalgebra k K} {w : SeminormPoint k K} (hle : R ≤ z) (hw : w.HasCenterOn R) (hw' : w.HasCenterOn z) :
    Dominates z R := by
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => ?_⟩⟩
  have h1 : w.v f < 1 := (hw.2 f hf.1).2.2 hf.2
  exact ((hw'.2 f (hle hf.1)).2.1 h1) hu

theorem le_of_mem_spec_blowupChart (hB : SubalgebraSpecProperties k) {R z : Subalgebra k K} {T : Set K} {j : K} (hz : z ∈ spec (normalizedBlowupChart R T j)) : R ≤ z := by
  have h1 : normalizedBlowupChart R T j ≤ z := (hB.spec_iff.1 hz).2.1
  intro x hx
  apply h1
  apply Algebra.subset_adjoin
  show IsIntegral _ x
  have hx' : x ∈ Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' T) := Algebra.subset_adjoin (Or.inl hx)
  exact isIntegral_algebraMap (R := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' T)) (x := ⟨x, hx'⟩)

theorem pullback_eq_spanIn_of_dominates (hI : IdealSheafProperties k) {X : BirationalSpace k K} {J : IdealSheaf k K} {R₁ R : Subalgebra k K} (hX : IsNormalSeparatedVariety X)
    (hR₁ : R₁ ∈ X) (hR : IsLocalSubalgebra R) (hd : Dominates R R₁) {g : K} (hg : J R₁ = spanIn R₁ {g}) :
    pullback X J R = spanIn R {g} := by
  rw [hI.pull_at hX hR₁ hR hd, hg, CoherentIdeals.spanIn_spanIn hd.1]

theorem isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties k) {X : BirationalSpace k K} {J : IdealSheaf k K} {R₁ R z : Subalgebra k K} (hX : IsNormalSeparatedVariety X)
    (hR₁ : R₁ ∈ X) (hR : IsLocalSubalgebra R) (hz : IsLocalSubalgebra z) (h1 : Dominates R R₁) (h2 : Dominates z R)
    (hP : IsPrincipalAt (pullback X J) R) : IsPrincipalAt (pullback X J) z := by
  obtain ⟨g, hg⟩ := hP
  refine ⟨g, ?_⟩
  rw [hI.pull_at hX hR₁ hz (CoherentIdeals.dominates_trans h2 h1), ← CoherentIdeals.spanIn_spanIn h2.1, ← hI.pull_at hX hR₁ hR h1, hg,
    CoherentIdeals.spanIn_spanIn h2.1]

theorem radicalIn_eq_radicalIn_prod_coordinates (hRS : RegularChartLogCoord k) {η : SeminormPoint k K} (C' : LogRegularLocalRing η) {p : K} (hp : p ∈ C'.R) (hp0 : p ≠ 0)
    (hmon : ∀ m ∈ C'.R, m ∈ monomials (principalIdeal p) C'.R ↔ C'.IsMonomial m) :
    radicalIn C'.R {p} = radicalIn C'.R {∏ i, C'.x i} := by
  obtain ⟨hxn, hmon', -⟩ := hRS.mon C'
  have hx : ∏ i, C'.x i ∈ C'.R := prod_mem (fun i _ => (hxn i).1)
  have hx0 : ∏ i, C'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C'.x_ne i
  apply Set.Subset.antisymm
  · have h1 : ∏ i, C'.x i ∈ monomials (principalIdeal (∏ i, C'.x i)) C'.R := ⟨hx, hx0, spanIn_subset_radicalIn hx⟩
    have h2 := (hmon _ hx).2 ((hmon' _ hx).2 h1)
    exact radicalIn_subset_of_mem (h2.2.2 (Submodule.subset_span rfl))
  · have h1 : p ∈ monomials (principalIdeal p) C'.R := ⟨hp, hp0, spanIn_subset_radicalIn hp⟩
    have h2 := (hmon' _ hp).1 ((hmon _ hp).1 h1)
    exact radicalIn_subset_of_mem (h2.2.2 (Submodule.subset_span rfl))

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.HasLogRegularGaussCenters
