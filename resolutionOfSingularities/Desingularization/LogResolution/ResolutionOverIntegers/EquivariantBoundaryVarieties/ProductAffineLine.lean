import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AdjoinElement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
theorem isUnitIn_mul {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩
theorem isUnitIn_one (R : Subalgebra k L) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩
theorem isUnitIn_of_dominates {S R : Subalgebra k L} (h : Dominates S R) {a : L} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h.1 ha.1, ha.2.1, h.1 ha.2.2⟩
theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k L} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, fun _ hx => h₁.2 (h₂.2 hx)⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isUnitIn_algebraMap_of_isUnitIn_comapBase {R' : Subalgebra k K'} {x : K} (h : IsUnitIn (comapBase R') x) : IsUnitIn R' (algebraMap K K' x) :=
  ⟨h.1, (_root_.map_ne_zero _).2 h.2.1, by rw [← map_inv₀]; exact h.2.2⟩

theorem dominates_comapBase {O' R' : Subalgebra k K'} (h : Dominates O' R') : Dominates (comapBase (K := K) O') (comapBase R') := by
  refine ⟨fun a ha => h.1 ha, fun x hx => ⟨h.1 hx.1, fun hu => ?_⟩⟩
  have h1 : algebraMap K K' x ∈ nonUnitsIn R' := ⟨hx.1, fun h' => hx.2 (isUnitIn_comapBase h')⟩
  exact (h.2 h1).2 (isUnitIn_algebraMap_of_isUnitIn_comapBase hu)

theorem forall_mem_or_inv_mem_comapBase {O' : Subalgebra k K'} (h : ∀ x : K', x ∈ O' ∨ x⁻¹ ∈ O') :
    ∀ x : K, x ∈ comapBase (K := K) O' ∨ x⁻¹ ∈ comapBase O' := by
  intro x
  rcases h (algebraMap K K' x) with h1 | h1
  · exact Or.inl h1
  · right; show algebraMap K K' x⁻¹ ∈ O'; rw [map_inv₀]; exact h1

variable [FaithfulSMul k K]

theorem exists_isUnitIn_mul_mem_adjoinElement (hB : ChartAxioms k) {A₁ A₂ R : Subalgebra k K} (hA₁R : A₁ ≤ R) (hR : R ∈ spec A₂) (μ : K') {y : K'}
    (hy : y ∈ adjoinElement A₁ μ) : ∃ d ∈ A₂, IsUnitIn R d ∧ algebraMap K K' d * y ∈ adjoinElement A₂ μ := by
  have hloc := (hB.spec_iff.1 hR).2
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · obtain ⟨p, hp, q, hq, hqu, hpq⟩ := hloc.2 a (hA₁R ha)
      refine ⟨q, hq, hqu, ?_⟩
      have : q * a = p := by rw [hpq]; have := hqu.2.1; field_simp
      show algebraMap K K' q * algebraMap K K' a ∈ adjoinElement A₂ μ
      rw [← map_mul, this]; exact mapToExtensionField_le_adjoinElement A₂ μ (algebraMap_mem_mapToExtensionField hp)
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, A₂.one_mem, isUnitIn_one R, by simpa using mem_adjoinElement_self A₂ μ⟩
  | algebraMap r =>
    exact ⟨1, A₂.one_mem, isUnitIn_one R, by simpa using (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.adjoinElement A₂ μ).algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hu₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hu₂, h₂⟩ := hy
    refine ⟨d₁ * d₂, A₂.mul_mem hd₁ hd₂, isUnitIn_mul hu₁ hu₂, ?_⟩
    have : algebraMap K K' (d₁ * d₂) * (x + y) = algebraMap K K' d₂ * (algebraMap K K' d₁ * x) +
        algebraMap K K' d₁ * (algebraMap K K' d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact (adjoinElement A₂ μ).add_mem ((adjoinElement A₂ μ).mul_mem (mapToExtensionField_le_adjoinElement A₂ μ (algebraMap_mem_mapToExtensionField hd₂)) h₁)
      ((adjoinElement A₂ μ).mul_mem (mapToExtensionField_le_adjoinElement A₂ μ (algebraMap_mem_mapToExtensionField hd₁)) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hu₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hu₂, h₂⟩ := hy
    refine ⟨d₁ * d₂, A₂.mul_mem hd₁ hd₂, isUnitIn_mul hu₁ hu₂, ?_⟩
    have : algebraMap K K' (d₁ * d₂) * (x * y) = (algebraMap K K' d₁ * x) * (algebraMap K K' d₂ * y) := by
      rw [map_mul]; ring
    rw [this]; exact (adjoinElement A₂ μ).mul_mem h₁ h₂

theorem mem_spec_adjoinElement_of_le_comapBase (hB : ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {A₁ A₂ : Subalgebra k K}
    (hA₁X : spec A₁ ⊆ X) (hA₂X : spec A₂ ⊆ X) {μ : K'} {R' : Subalgebra k K'} (hR' : R' ∈ spec (adjoinElement A₁ μ))
    (h2 : A₂ ≤ comapBase R') : R' ∈ spec (adjoinElement A₂ μ) := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨hloc, hle, hfrac⟩ := hB.spec_iff.1 hR'
  have h1 : A₁ ≤ comapBase R' := fun a ha => hle (mapToExtensionField_le_adjoinElement A₁ μ (algebraMap_mem_mapToExtensionField ha))
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) h1
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) h2
  have heq : R₁ = R₂ := hV.dom_eq hX (hA₁X hR₁) (hA₂X hR₂) (isLocalSubalgebra_comapBase hloc) hd₁ hd₂
  have hA₁R : A₁ ≤ R₂ := heq ▸ le_of_mem_spec hR₁
  refine hB.spec_iff.2 ⟨hloc, ?_, ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | hx)
    · exact h2 ha
    · rw [Set.mem_singleton_iff.1 hx]; exact hle (mem_adjoinElement_self A₁ μ)
  · intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfrac x hx
    obtain ⟨d, hd, hdu, hda⟩ := exists_isUnitIn_mul_mem_adjoinElement hB hA₁R hR₂ μ ha
    obtain ⟨e, he, heu, heb⟩ := exists_isUnitIn_mul_mem_adjoinElement hB hA₁R hR₂ μ hb
    have hdu' : IsUnitIn R' (algebraMap K K' d) := isUnitIn_algebraMap_of_isUnitIn_comapBase (isUnitIn_of_dominates hd₂ hdu)
    have heu' : IsUnitIn R' (algebraMap K K' e) := isUnitIn_algebraMap_of_isUnitIn_comapBase (isUnitIn_of_dominates hd₂ heu)
    refine ⟨algebraMap K K' e * (algebraMap K K' d * a),
      (adjoinElement A₂ μ).mul_mem (mapToExtensionField_le_adjoinElement A₂ μ (algebraMap_mem_mapToExtensionField he)) hda,
      algebraMap K K' d * (algebraMap K K' e * b), (adjoinElement A₂ μ).mul_mem (mapToExtensionField_le_adjoinElement A₂ μ (algebraMap_mem_mapToExtensionField hd)) heb,
      isUnitIn_mul hdu' (isUnitIn_mul heu' hbu), ?_⟩
    have := hdu'.2.1; have := heu'.2.1; have := hbu.2.1
    field_simp

theorem isLocalSubalgebra_and_exists_dominates_of_mem_productAffineLine (hB : ChartAxioms k) {X : PointSpace k K} {μ : K'} {R' : Subalgebra k K'} (hR' : R' ∈ productAffineLine X μ) :
    IsLocalSubalgebra R' ∧ ∃ R ∈ X, Dominates (comapBase R') R := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨A, -, hAX, h⟩ : ∃ A, IsNormalAffineChart A ∧ spec A ⊆ X ∧ R' ∈ spec (adjoinElement A μ) := hR'
  obtain ⟨hloc, hle, -⟩ := hB.spec_iff.1 h
  have h1 : A ≤ comapBase R' := fun a ha => hle (mapToExtensionField_le_adjoinElement A μ (algebraMap_mem_mapToExtensionField ha))
  obtain ⟨R, ⟨hR, hd⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) h1
  exact ⟨hloc, R, hAX hR, hd⟩

theorem mem_spec_adjoinElement_of_mem_productAffineLine (hB : ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {μ : K'}
    {R' : Subalgebra k K'} (hR' : R' ∈ productAffineLine X μ) {A R : Subalgebra k K} (hAX : spec A ⊆ X) (hRA : R ∈ spec A)
    (hd : Dominates (comapBase R') R) : R' ∈ spec (adjoinElement A μ) := by
  obtain ⟨A₀, -, hA₀X, h⟩ : ∃ A, IsNormalAffineChart A ∧ spec A ⊆ X ∧ R' ∈ spec (adjoinElement A μ) := hR'
  exact mem_spec_adjoinElement_of_le_comapBase hB hV hX hA₀X hAX h ((le_of_mem_spec hRA).trans hd.1)

theorem isNormalVariety_productAffineLine (hB : ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {μ : K'}
    (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) : IsNormalVariety (productAffineLine X μ) := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨⟨s, hsf, hsne, hsc, hXs⟩, hsep⟩ := hX
  have hX' : IsNormalVariety X := ⟨⟨s, hsf, hsne, hsc, hXs⟩, hsep⟩
  have hsX : ∀ A ∈ s, spec A ⊆ X := fun A hA => hXs ▸ Set.subset_biUnion_of_mem hA
  refine ⟨⟨(fun A => adjoinElement A μ) '' s, hsf.image _, hsne.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact isNormalAffineChart_adjoinElement (hsc A hA) htr hadj
  · ext R'
    constructor
    · intro hR'
      obtain ⟨-, R, hR, hd⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_productAffineLine hB hR'
      have hR2 := hR
      rw [hXs] at hR2
      simp only [Set.mem_iUnion] at hR2
      obtain ⟨A, hA, hRA⟩ := hR2
      exact Set.mem_biUnion ⟨A, hA, rfl⟩ (mem_spec_adjoinElement_of_mem_productAffineLine hB hV hX' hR' (hsX A hA) hRA hd)
    · intro h
      simp only [Set.mem_iUnion] at h
      obtain ⟨_, ⟨A, hA, rfl⟩, h⟩ := h
      exact ⟨A, hsc A hA, hsX A hA, h⟩
  · intro R₁' h₁ R₂' h₂ O hO d₁ d₂
    obtain ⟨-, R₁, hR₁, e₁⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_productAffineLine hB h₁
    obtain ⟨-, R₂, hR₂, e₂⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_productAffineLine hB h₂
    have hval := forall_mem_or_inv_mem_comapBase (K := K) hO
    have := hsep R₁ hR₁ R₂ hR₂ (comapBase O) hval (dominates_trans (dominates_comapBase d₁) e₁) (dominates_trans (dominates_comapBase d₂) e₂)
    subst this
    obtain ⟨A, -, hRA, hAX⟩ := hV.pt hX' hR₁
    have m₁ := mem_spec_adjoinElement_of_mem_productAffineLine hB hV hX' h₁ hAX hRA e₁
    have m₂ := mem_spec_adjoinElement_of_mem_productAffineLine hB hV hX' h₂ hAX hRA e₂
    have hOl := (hB.val hO).1
    obtain ⟨_, -, huniq⟩ := hB.centre hOl ((le_of_mem_spec m₂).trans d₂.1)
    exact (huniq R₁' ⟨m₁, d₁⟩).trans (huniq R₂' ⟨m₂, d₂⟩).symm

theorem pullToExtension_eq_spanIn_image (hB : ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {A : Subalgebra k K}
    (hAX : spec A ⊆ X) {I : IdealSheaf k K} {T : Set K} (hI : ∀ R ∈ spec A, I R = spanIn R T)
    {R' : Subalgebra k K'} (hloc : IsLocalSubalgebra R') (hA : A ≤ comapBase R') :
    pullToExtension X I R' = spanIn R' (algebraMap K K' '' T) := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨R, ⟨hR, hd⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) hA
  have hset : {f | ∃ R₁ ∈ X, Dominates (comapBase R') R₁ ∧ f ∈ I R₁} = I R := by
    ext f; constructor
    · rintro ⟨R₁, hR₁, hd₁, hf⟩
      rwa [hV.dom_eq hX hR₁ (hAX hR) (isLocalSubalgebra_comapBase hloc) hd₁ hd] at hf
    · intro hf; exact ⟨R, hAX hR, hd, hf⟩
  unfold pullToExtension; rw [hset, hI R hR]
  show (Submodule.span R' (algebraMap K K' '' spanIn R T) : Set K') = Submodule.span R' (algebraMap K K' '' T)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact algebraMap_mem_spanIn_image (K' := K') (R' := R') (fun a ha => hd.1 ha) hf
  · exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
