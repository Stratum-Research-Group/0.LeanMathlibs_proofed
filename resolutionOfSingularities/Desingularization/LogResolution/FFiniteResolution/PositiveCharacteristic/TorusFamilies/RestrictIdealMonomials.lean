import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueImageUnits
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isOpenIn_self (hVar : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨le_rfl, fun _ hR => hVar.pt hX hR⟩

theorem isEssentiallyFiniteType_of_mem (hVar : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsEssentiallyFiniteType R := by
  obtain ⟨A, hA, hRA, -⟩ := hVar.pt hX hR
  exact ⟨A, hA.1, hA.2.1, hRA⟩

theorem isPoint_of_mem (hVar : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hVar.pt hX hR
  exact ⟨A, hA, hRA⟩

theorem coherentIdeal_apply_subset (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R :=
  (hIdealSheafProperties.at_pt (isOpenIn_self hVar hX) hJ hR).1

theorem isLocalSubalgebra_of_mem_restrictSpace (hBase : SubalgebraSpecProperties k) {X : BirationalSpace k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R' : Subalgebra k K'}
    (h : R' ∈ restrictSpace X ρ) : IsLocalSubalgebra R' := by
  obtain ⟨_, _, hsp⟩ := h
  exact (hBase.spec_iff.mp hsp).1

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {g : K} (hg : g ∈ spanIn R S) (hu : IsUnitIn R g) :
    (1 : K) ∈ spanIn R S := by
  have h1 := mul_mem_spanIn hu.2.2 hg
  rwa [inv_mul_cancel₀ hu.2.1] at h1

theorem residueMap_mem_radicalIn_of_mem_monomials (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hCB : TransverseCutProperties k)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (π₀ φ : IdealSheaf k K) (hπ : IsCoherentIdeal X π₀) (hφ : IsCoherentIdeal X φ)
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) {r c : ℕ}
    (hcut : ∀ R ∈ X, R ≤ ξ → (1 : K) ∈ φ R → IsCutOutByBoundary π₀ ξ R r c)
    {R' : Subalgebra k K'} {R : Subalgebra k K} (hB : LiesOverInClosure X ρ R' R)
    (a g : ξ) (ha : (a : K) ∈ monomials π₀ R) (haξ : IsUnitIn ξ (a : K)) (hg : (g : K) ∈ φ R) :
    ρ g ∈ radicalIn R' {ρ a} := by
  obtain ⟨hRX, hRξ, hdom⟩ := hB
  have hgR : (g : K) ∈ R := coherentIdeal_apply_subset hVar hIdealSheafProperties hX hφ hRX hg
  have himR : ∀ f : ξ, (f : K) ∈ R → ρ f ∈ R' := fun f hf => hdom.1 (residueMap_mem_residueImage ρ f hf)
  by_contra hcon
  rw [mem_radicalIn_iff (himR g hgR), Ideal.radical_eq_sInf, Ideal.mem_sInf] at hcon
  push Not at hcon
  obtain ⟨P', ⟨hle, hP'⟩, hgP'⟩ := hcon
  let f : R →ₐ[k] R' := AlgHom.codRestrict ((ρ.comp (Subalgebra.inclusion hRξ))) R'
    (fun x => himR _ x.2)
  let P : Ideal R := Ideal.comap f.toRingHom P'
  have : P.IsPrime := Ideal.IsPrime.comap _
  have hfv : ∀ (x : K) (hx : x ∈ R), ((f ⟨x, hx⟩ : R') : K') = ρ ⟨x, hRξ hx⟩ := fun _ _ => rfl
  have haP : (⟨a, ha.1⟩ : R) ∈ P := by
    show f ⟨a, ha.1⟩ ∈ P'
    apply hle; rw [mem_ideal_iff_mem_spanIn]; apply mem_spanIn_of_mem; rw [hfv]; rfl
  have hgP : (⟨g, hgR⟩ : R) ∉ P := by
    intro h; apply hgP'; exact h
  set R₁ := localizationAt R P with hR₁
  have hR₁s : R₁ ∈ spec R := ⟨P, inferInstance, rfl⟩
  have hR₁X : R₁ ∈ X ∧ R ≤ R₁ := (hVar.gen hX hRX).mp hR₁s
  have hR₁ξ : R₁ ≤ ξ := by
    intro z hz
    obtain ⟨a', b, hb, rfl⟩ := localizationAt_le_localizationAtPrime R P hz
    have hbu : IsUnitIn ξ (b : K) := by
      by_contra hbu
      apply hb
      show f b ∈ P'
      have : f b = 0 := Subtype.ext (by rw [show b = ⟨b, b.2⟩ from rfl, hfv]; exact residueMap_eq_zero_of_not_isUnitIn hρ hbu)
      rw [this]; exact P'.zero_mem
    rw [div_eq_mul_inv]
    exact ξ.mul_mem (hRξ a'.2) hbu.2.2
  have hgu : IsUnitIn R₁ (g : K) := (isUnitIn_localizationAt_iff R P ⟨g, hgR⟩).mpr hgP
  have hau : ¬ IsUnitIn R₁ (a : K) := fun h => ((isUnitIn_localizationAt_iff R P ⟨a, ha.1⟩).mp h) haP
  have hφ1 : (1 : K) ∈ φ R₁ := by
    rw [hIdealSheafProperties.gen hX hφ hRX hR₁X.1 hR₁X.2]
    exact one_mem_spanIn_of_isUnitIn (mem_spanIn_of_mem R₁ hg) hgu
  have hC := hCB π₀ ξ R₁ ρ r c (isEssentiallyFiniteType_of_mem hVar hX hR₁X.1) ((hVar.gen hX hR₁X.1).mpr ⟨hξ, hR₁ξ⟩) hρ
    (hcut R₁ hR₁X.1 hR₁ξ hφ1)
  have hπ₁ : π₀ R₁ ⊆ radicalIn R₁ {(a : K)} := by
    rw [hIdealSheafProperties.gen hX hπ hRX hR₁X.1 hR₁X.2]
    exact spanIn_subset_radicalIn ((ha.2.2).trans (radicalIn_mono_subalgebra hR₁X.2 _))
  have hπ₁' : π₀ R₁ ⊆ R₁ := fun x hx => (hπ₁ hx).1
  have hm1 : (a : K) ∈ monomials π₀ R₁ := ⟨hR₁X.2 ha.1, ha.2.1, hπ₁⟩
  have hm2 : (1 : K) ∈ monomials π₀ R₁ := ⟨R₁.one_mem, one_ne_zero, by rw [radicalIn_singleton_one]; exact hπ₁'⟩
  have hfin := hC.2.2.2.2.1 _ hm1 _ hm2 (by rw [div_one]; exact haξ)
  rw [div_one] at hfin
  exact hau hfin
end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residueMap_mem_monomials_restrictIdeal (hBase : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hCB : TransverseCutProperties k) (hRB : ClosureNormalizationProperties k)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (π₀ φ : IdealSheaf k K) (hπ : IsCoherentIdeal X π₀) (hφ : IsCoherentIdeal X φ)
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) {r c : ℕ}
    (hcut : ∀ R ∈ X, R ≤ ξ → (1 : K) ∈ φ R → IsCutOutByBoundary π₀ ξ R r c)
    {R' : Subalgebra k K'} {R : Subalgebra k K} (hR' : R' ∈ restrictSpace X ρ) (hB : LiesOverInClosure X ρ R' R)
    (hpr : IsPrincipalAt φ R) (a : ξ) (ha : (a : K) ∈ monomials π₀ R) (ha0 : ρ a ≠ 0) :
    ρ a ∈ monomials (restrictIdeal X ρ φ) R' := by
  have haξ : IsUnitIn ξ (a : K) := by
    by_contra h; exact ha0 (residueMap_eq_zero_of_not_isUnitIn hρ h)
  have hL := isLocalSubalgebra_of_mem_restrictSpace hBase hR'
  have hres := (hRB X ξ ρ hX hξ hρ).2.2.2.2.1 φ R' R hL hB
  obtain ⟨g₀, hg₀⟩ := hpr
  have hg₀R : g₀ ∈ φ R := by rw [hg₀]; exact mem_spanIn_of_mem R rfl
  have hg₀ξ : g₀ ∈ ξ := hB.2.1 (coherentIdeal_apply_subset hVar hIdealSheafProperties hX hφ hB.1 hg₀R)
  have hrad := residueMap_mem_radicalIn_of_mem_monomials hVar hIdealSheafProperties hCB hX π₀ φ hπ hφ hξ hρ hcut hB a ⟨g₀, hg₀ξ⟩ ha haξ hg₀R
  refine ⟨hB.2.2.1 (residueMap_mem_residueImage ρ a ha.1), ha0, ?_⟩
  rw [hres]
  apply spanIn_subset_radicalIn
  rintro z ⟨f, hf, rfl⟩
  rw [hg₀] at hf
  obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp hf
  have hhξ : h ∈ ξ := hB.2.1 hh
  have hfe : f = ⟨h, hhξ⟩ * ⟨g₀, hg₀ξ⟩ := Subtype.ext he
  rw [hfe, map_mul]
  exact mul_mem_radicalIn (hB.2.2.1 (residueMap_mem_residueImage ρ _ hh)) hrad
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
