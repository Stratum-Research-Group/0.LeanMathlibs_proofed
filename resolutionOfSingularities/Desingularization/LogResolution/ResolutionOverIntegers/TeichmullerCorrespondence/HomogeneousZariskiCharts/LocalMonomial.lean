import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AssociatedAndPrimeElements
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

def IsLocalMonomial (R : Subalgebra Λ K) (JR : Set K) : Prop :=
  ∃ (n : ℕ) (x : Fin n → K) (e : Fin n → ℕ), (∀ c, x c ∈ R ∧ x c ≠ 0 ∧ IsPrimeIn R (spanIn R {x c})) ∧
    JR = spanIn R {∏ c, x c ^ e c}

theorem isLocalMonomial_of_isStrictNormalCrossingsPrincipal (hm0 : MonomialIdealIntersectColonPrime Λ) {A : Subalgebra Λ K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {S : Set K} (hSA : S ⊆ A)
    {J : IdealSheaf Λ K} {R : Subalgebra Λ K} (hR : R ∈ spec A) (hJ : J R = spanIn R S) (hsnc : IsStrictNormalCrossingsPrincipal J R) :
    IsLocalMonomial R (J R) := by
  obtain ⟨⟨C, hSC⟩, g, hg⟩ := hsnc
  have hAR : A ≤ R := AwayLocalization.le_of_mem_spec hR
  have hJsub : J R ⊆ R := hJ ▸ spanIn_subset (fun x hx => hAR (hSA hx))
  have hgR : g ∈ R := hJsub (hg ▸ mem_spanIn_of_mem rfl)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
    have hmr : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ radicalIn R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} :=
      ⟨C.mem a₀ ha₀, 1, by rw [pow_one]; exact mem_spanIn_of_mem rfl⟩
    rw [← hrad] at hmr
    obtain ⟨-, n, hn⟩ := hmr
    have hn' := spanIn_subset_spanIn (show J R ⊆ spanIn R {(0 : K)} from fun z hz => by rw [hg] at hz; exact hz) hn
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton_iff.1 hn'
    rw [mul_zero] at hr
    exact pow_ne_zero n (Units.ne_zero _) hr
  have hsub : J R ⊆ radicalIn R {g} := fun f hf => ⟨hJsub hf, 1, by rw [pow_one, ← hg]; exact hf⟩
  obtain ⟨a, haQ, u, hu, hga⟩ := C.mono g hgR hg0 hsub
  have hnn := (hSC a).1 haQ
  have hae : a = fun c => (((fun c => (a c).toNat) c : ℕ) : ℤ) :=
    funext fun c => (Int.toNat_of_nonneg (hnn c)).symm
  rw [hae, MonomialDegreeIdeal.coe_prod_chartUnits_zpow] at hga
  refine ⟨C.r, C.boundaryEquation, fun c => (a c).toNat, fun c => ⟨MonomialDegreeIdeal.boundaryEquation_mem C hSC c, Units.ne_zero _, ?_⟩, ?_⟩
  · obtain ⟨-, -, h3⟩ := hm0 K J R C ⟨A, hA, hR⟩ hSC
    obtain ⟨h31, h32⟩ := h3 {c}
    unfold boundaryStratumIdeal at h31 h32
    rw [Set.image_singleton] at h31 h32
    exact ⟨h31, h32⟩
  · refine hg.trans ?_
    rw [hga]; exact AssociatedIn.spanIn_eq (R := R) ⟨u, hu, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
