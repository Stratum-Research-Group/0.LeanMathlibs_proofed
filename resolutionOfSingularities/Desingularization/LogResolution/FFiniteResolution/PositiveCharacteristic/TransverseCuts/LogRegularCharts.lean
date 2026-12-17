import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.SncWhereRadiusIsUnit
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

lemma isOpenIn_self (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

lemma dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

lemma dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

lemma liesOver_trans {W₁ W₂ W₃ : BirationalSpace k K} (h₁ : BirationalSubalgebras.LiesOver W₁ W₂) (h₂ : BirationalSubalgebras.LiesOver W₂ W₃) : BirationalSubalgebras.LiesOver W₁ W₃ := by
  intro R hR
  obtain ⟨R₂, hR₂, d₂⟩ := h₁ R hR
  obtain ⟨R₃, hR₃, d₃⟩ := h₂ R₂ hR₂
  exact ⟨R₃, hR₃, dominates_trans d₂ d₃⟩

lemma isSimpleNormalCrossingsAt_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π' R = π R) (hs : IsSimpleNormalCrossingsAt π R) : IsSimpleNormalCrossingsAt π' R := by
  unfold IsSimpleNormalCrossingsAt; rw [h]; exact hs

lemma isLogRegular_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π' R = π R) (hs : IsLogRegular π R) : IsLogRegular π' R := by
  unfold IsLogRegular; rw [h]; exact hs

lemma isLogRegular_of_isSimpleNormalCrossingsAt {π : IdealSheaf k K} {R : Subalgebra k K} (hs : IsSimpleNormalCrossingsAt π R) : IsLogRegular π R := ⟨hs.choose⟩

lemma isMonomialIdeal_congr {π π' J J' : IdealSheaf k K} {R : Subalgebra k K} (hπ : π' R = π R) (hJ : J' R = J R)
    (h : IsMonomialIdeal π J R) : IsMonomialIdeal π' J' R := by
  unfold IsMonomialIdeal monomials at *; rw [hπ, hJ]; exact h

lemma transverseCutWithBoundaryIdeals_congr {π π' : IdealSheaf k K} {ξ R : Subalgebra k K} {r : ℕ} {E E' : Fin r → IdealSheaf k K} {c : ℕ}
    (hπ : π' R = π R) (hE : ∀ i, E' i R = E i R) (h : TransverseCutWithBoundaryIdeals π ξ R E c) : TransverseCutWithBoundaryIdeals π' ξ R E' c := by
  unfold TransverseCutWithBoundaryIdeals at *; rw [hπ]; simp only [hE]; exact h

lemma spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

lemma subset_spanIn {R : Subalgebra k K} (S : Set K) : S ⊆ spanIn R S := Submodule.subset_span

lemma spanIn_subset_of_spanIn_eq {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) (hT : spanIn R T = T) : spanIn R S ⊆ T := by
  rw [← hT]; exact spanIn_mono h

lemma spanIn_spanIn {R : Subalgebra k K} (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

lemma spanIn_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    show (a : K) * 1 ∈ R
    rw [mul_one]; exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by show x * 1 = x; rw [mul_one]⟩

lemma spanIn_le_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  rw [← spanIn_one R]; exact spanIn_subset_of_spanIn_eq (h.trans (by rw [spanIn_one])) (spanIn_spanIn _)

lemma isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma one_not_mem_nonUnitsIn (R : Subalgebra k K) : (1 : K) ∉ nonUnitsIn R := fun h => h.2 (isUnitIn_one R)

lemma mul_mem_nonUnitsIn {R : Subalgebra k K} {a b : K} (ha : a ∈ nonUnitsIn R) (hb : b ∈ R) : a * b ∈ nonUnitsIn R := by
  refine ⟨R.mul_mem ha.1 hb, fun hu => ha.2 ⟨ha.1, ?_, ?_⟩⟩
  · rintro rfl; exact hu.2.1 (zero_mul b)
  · have e : a⁻¹ = b * (a * b)⁻¹ := by
      have hab := hu.2.1
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
      field_simp
    rw [e]; exact R.mul_mem hb hu.2.2

lemma mem_of_le_of_isOpenIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : IsOpenIn V W)
    {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ W) (hle : R ≤ R') : R' ∈ V := by
  obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hR
  have : R' ∈ spec R := (hV.gen hW (hVW.1 hR)).2 ⟨hR', hle⟩
  exact hAV (hB.trans hRA this)

lemma isPrincipalAt_unitIdeal (R : Subalgebra k K) : IsPrincipalAt (unitIdeal : IdealSheaf k K) R := ⟨1, (spanIn_one R).symm⟩

lemma powIdeal_zero (J : IdealSheaf k K) : powIdeal J 0 = unitIdeal := by
  funext R; ext x
  show x ∈ (((Submodule.span R (J R)) ^ 0 : Submodule R K) : Set K) ↔ x ∈ (R : Set K)
  rw [pow_zero, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro h; exact ⟨⟨x, h⟩, rfl⟩

lemma subset_of_isCoherentIdeal (hI : IdealSheafProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : J R ⊆ R := (hI.at_pt (isOpenIn_self hV hW) hJ hR).1

lemma spanIn_eq_of_isCoherentIdeal (hI : IdealSheafProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : spanIn R (J R) = J R := (hI.at_pt (isOpenIn_self hV hW) hJ hR).2.1

lemma exists_ne_zero_mem_of_isCoherentIdeal (hI : IdealSheafProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf⟩, e⟩ := hI.at_pt (isOpenIn_self hV hW) hJ hR
  exact ⟨f, by rw [e]; exact subset_spanIn T hfT, hf⟩

lemma isCoherentIdeal_unitIdeal (hI : IdealSheafProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : IsCoherentIdeal W (unitIdeal : IdealSheaf k K) :=
  (hI.ops hJ hJ).2.2.2.2

lemma normalizedBlowup_unitIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : normalizedBlowup W unitIdeal = W := by
  have h1 := isCoherentIdeal_unitIdeal hI hJ
  have hv := hN.var hW h1
  ext R'
  constructor
  · intro h
    obtain ⟨R, hR, hd⟩ := hv.2.1.1 R' h
    have hRn : R ∈ normalizedBlowup W unitIdeal := (hN.of_princ hW h1 hR).2 (isPrincipalAt_unitIdeal R)
    have e : R' = R := hV.dom_eq hv.1 h hRn (isLocalSubalgebra_of_mem hB hV hv.1 h) (dominates_refl R') hd
    exact e ▸ hR
  · intro h; exact (hN.of_princ hW h1 h).2 (isPrincipalAt_unitIdeal R')

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
