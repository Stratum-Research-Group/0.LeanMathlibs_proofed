import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalChartOfPreChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem away_le_of_isUnitIn {A R : Subalgebra k K} (hAR : A ≤ R) {s : K} (hs : IsUnitIn R s) : away A s ≤ R := by
  unfold away
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hAR hx
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hs.2.2

noncomputable def restrictCodomain {R : Subalgebra k K} {S : Type u} [CommRing S] (σ : S →+* K) (h : ∀ x, σ x ∈ R) : S →+* R :=
  σ.codRestrict R h

noncomputable def comapMaximalIdeal {R : Subalgebra k K} [IsLocalRing R] {S : Type u} [CommRing S] (σ : S →+* K) (h : ∀ x, σ x ∈ R) :
    Ideal S :=
  (IsLocalRing.maximalIdeal R).comap (restrictCodomain σ h)

instance instIsPrimeComapMaximalIdeal {R : Subalgebra k K} [IsLocalRing R] {S : Type u} [CommRing S] (σ : S →+* K) (h : ∀ x, σ x ∈ R) :
    (comapMaximalIdeal σ h).IsPrime := Ideal.comap_isPrime _ _

theorem mem_comapMaximalIdeal_iff {R : Subalgebra k K} [IsLocalRing R] {S : Type u} [CommRing S] (σ : S →+* K) (h : ∀ x, σ x ∈ R) (x : S) :
    x ∈ comapMaximalIdeal σ h ↔ σ x ∈ nonUnitsIn R := by
  show restrictCodomain σ h x ∈ IsLocalRing.maximalIdeal R ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hc : ((restrictCodomain σ h x : R) : K) = σ x := rfl
  rw [← (chartAxioms_of_isNoetherianRing k).isU_iff, hc]
  exact ⟨fun h' => ⟨h x, h'⟩, fun h' => h'.2⟩

theorem not_mem_comapMaximalIdeal_iff {R : Subalgebra k K} [IsLocalRing R] {S : Type u} [CommRing S] (σ : S →+* K) (h : ∀ x, σ x ∈ R)
    (x : S) : x ∉ comapMaximalIdeal σ h ↔ IsUnitIn R (σ x) := by
  rw [mem_comapMaximalIdeal_iff]
  exact ⟨fun h' => by
    by_contra h''
    exact h' ⟨h x, h''⟩, fun h' h'' => h''.2 h'⟩

theorem unitMonomial_mem_nonUnitsIn {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) {q : Fin C.r → ℤ} (hq : q ∈ C.Q)
    (hq0 : q ≠ 0) : unitMonomial C.e q ∈ nonUnitsIn R := by
  refine ⟨C.mem q hq, fun hu => hq0 ?_⟩
  exact C.inj q hq 0 C.Q.zero_mem (unitMonomial C.e q) hu (by
    show unitMonomial C.e q = unitMonomial C.e q * unitMonomial C.e 0
    simp [unitMonomial])

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
