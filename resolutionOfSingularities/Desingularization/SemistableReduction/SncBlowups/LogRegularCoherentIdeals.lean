import Desingularization.SemistableReduction.SncBlowups.UnitRadiusSncDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

lemma isOpenSubspace_self (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

lemma dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

lemma dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Desingularization.LogRegularModels.Dominates R₁ R₂) (h₂ : Desingularization.LogRegularModels.Dominates R₂ R₃) : Desingularization.LogRegularModels.Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

lemma liesOver_trans {W₁ W₂ W₃ : Desingularization.LogRegularModels.Model k K} (h₁ : BirationalAlgebra.LiesOver W₁ W₂) (h₂ : BirationalAlgebra.LiesOver W₂ W₃) : BirationalAlgebra.LiesOver W₁ W₃ := by
  intro R hR
  obtain ⟨R₂, hR₂, d₂⟩ := h₁ R hR
  obtain ⟨R₃, hR₃, d₃⟩ := h₂ R₂ hR₂
  exact ⟨R₃, hR₃, dominates_trans d₂ d₃⟩

lemma isRegularWithNormalCrossings_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π' R = π R) (hs : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings; rw [h]; exact hs

lemma isLogRegular_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π' R = π R) (hs : Desingularization.LogRegularModels.IsLogRegular π R) : Desingularization.LogRegularModels.IsLogRegular π' R := by
  unfold Desingularization.LogRegularModels.IsLogRegular; rw [h]; exact hs

lemma isLogRegular_of_isRegularWithNormalCrossings {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hs : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) : Desingularization.LogRegularModels.IsLogRegular π R := ⟨hs.choose⟩

lemma isMonomialIdeal_congr {π π' J J' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π' R = π R) (hJ : J' R = J R)
    (h : Desingularization.LogRegularModels.IsMonomialIdeal π J R) : Desingularization.LogRegularModels.IsMonomialIdeal π' J' R := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal Desingularization.LogRegularModels.monomials at *; rw [hπ, hJ]; exact h

lemma cutWithBoundaryIdeals_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {ξ R : Subalgebra k K} {r : ℕ} {E E' : Fin r → Desingularization.LogRegularModels.IdealSheaf k K} {c : ℕ}
    (hπ : π' R = π R) (hE : ∀ i, E' i R = E i R) (h : CutWithBoundaryIdeals π ξ R E c) : CutWithBoundaryIdeals π' ξ R E' c := by
  unfold CutWithBoundaryIdeals at *; rw [hπ]; simp only [hE]; exact h

lemma spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : R') hx

lemma spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_mono h

lemma subset_spanIn {R : Subalgebra k K} (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span

lemma spanIn_subset_of_subset_of_spanIn_eq {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) (hT : Desingularization.LogRegularModels.spanIn R T = T) : Desingularization.LogRegularModels.spanIn R S ⊆ T := by
  rw [← hT]; exact spanIn_mono h

lemma spanIn_spanIn {R : Subalgebra k K} (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]

lemma spanIn_singleton_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  ext x
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    show (a : K) * 1 ∈ R
    rw [mul_one]; exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by show x * 1 = x; rw [mul_one]⟩

lemma spanIn_subset_coe {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  rw [← spanIn_singleton_one R]; exact spanIn_subset_of_subset_of_spanIn_eq (h.trans (by rw [spanIn_singleton_one])) (spanIn_spanIn _)

lemma isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma one_not_mem_nonUnits (R : Subalgebra k K) : (1 : K) ∉ Desingularization.LogRegularModels.nonUnits R := fun h => h.2 (isUnitIn_one R)

lemma mul_mem_nonUnits {R : Subalgebra k K} {a b : K} (ha : a ∈ Desingularization.LogRegularModels.nonUnits R) (hb : b ∈ R) : a * b ∈ Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨R.mul_mem ha.1 hb, fun hu => ha.2 ⟨ha.1, ?_, ?_⟩⟩
  · rintro rfl; exact hu.2.1 (zero_mul b)
  · have e : a⁻¹ = b * (a * b)⁻¹ := by
      have hab := hu.2.1
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
      field_simp
    rw [e]; exact R.mul_mem hb hu.2.2

lemma mem_of_isOpenSubspace_of_le (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {V W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W)
    {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ W) (hle : R ≤ R') : R' ∈ V := by
  obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hR
  have : R' ∈ Desingularization.LogRegularModels.spec R := (hV.gen hW (hVW.1 hR)).2 ⟨hR', hle⟩
  exact hAV (hB.trans hRA this)

lemma isPrincipalAt_oneIdeal (R : Subalgebra k K) : IsPrincipalAt (oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) R := ⟨1, (spanIn_singleton_one R).symm⟩

lemma powIdeal_zero (J : Desingularization.LogRegularModels.IdealSheaf k K) : powIdeal J 0 = oneIdeal := by
  funext R; ext x
  show x ∈ (((Submodule.span R (J R)) ^ 0 : Submodule R K) : Set K) ↔ x ∈ (R : Set K)
  rw [pow_zero, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro h; exact ⟨⟨x, h⟩, rfl⟩

lemma subset_of_isCoherentIdeal (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : J R ⊆ R := (hI.at_pt (isOpenSubspace_self hV hW) hJ hR).1

lemma spanIn_eq_of_isCoherentIdeal (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : Desingularization.LogRegularModels.spanIn R (J R) = J R := (hI.at_pt (isOpenSubspace_self hV hW) hJ hR).2.1

lemma exists_ne_zero_mem_of_isCoherentIdeal (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf⟩, e⟩ := hI.at_pt (isOpenSubspace_self hV hW) hJ hR
  exact ⟨f, by rw [e]; exact subset_spanIn T hfT, hf⟩

lemma isCoherentIdeal_oneIdeal (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) : Desingularization.LogRegularModels.IsCoherentIdeal W (oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) :=
  (hI.ops hJ hJ).2.2.2.2

lemma normalizedBlowup_oneIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) : Desingularization.LogRegularModels.normalizedBlowup W oneIdeal = W := by
  have h1 := isCoherentIdeal_oneIdeal hI hJ
  have hv := hN.var hW h1
  ext R'
  constructor
  · intro h
    obtain ⟨R, hR, hd⟩ := hv.2.1.1 R' h
    have hRn : R ∈ Desingularization.LogRegularModels.normalizedBlowup W oneIdeal := (hN.of_princ hW h1 hR).2 (isPrincipalAt_oneIdeal R)
    have e : R' = R := hV.dom_eq hv.1 h hRn (isLocalSubalgebra_of_mem hB hV hv.1 h) (dominates_refl R') hd
    exact e ▸ hR
  · intro h; exact (hN.of_princ hW h1 h).2 (isPrincipalAt_oneIdeal R')

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
