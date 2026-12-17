import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.PowerFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open scoped BigOperators
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_extendsToRegularSystem_of_logCoordinates (R : Subalgebra Λ K) [IsLocalRing R] {πR : Set K} (C : LogCoordinates R πR)
    (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ x : Fin C.r → R, ExtendsToRegularSystem x ∧ (∀ i, (x i : K) = C.e i) ∧ ∃ α : Fin C.r → ℕ, (∀ i, 1 ≤ α i) ∧
      radicalIn R πR = radicalIn R {((∏ i, x i ^ α i : R) : K)} := by
  classical
  have hQ : ∀ b, b ∈ C.Q ↔ ∀ i, 0 ≤ b i := hC
  have hsQ : ∀ i, (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q := fun i =>
    (hQ _).2 (fun j => by by_cases h : j = i <;> simp [h])
  have hsingle : ∀ i, ((∏ j, C.e j ^ (Pi.single i 1 : Fin C.r → ℤ) j : Kˣ) : K) = C.e i := by
    intro i
    rw [SncPrincipalIffRegularMonomial.coe_prod_zpow_eq_prod_pow_toNat _ _ ((hQ _).1 (hsQ i)),
      Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
    simp
  let x : Fin C.r → R := fun i => ⟨C.e i, hsingle i ▸ C.mem _ (hsQ i)⟩
  have hmonoR : ∀ b ∈ C.Q, ((∏ i, C.e i ^ b i : Kˣ) : K) = ((∏ i, x i ^ (b i).toNat : R) : K) := by
    intro b hb
    rw [SncPrincipalIffRegularMonomial.coe_prod_zpow_eq_prod_pow_toNat _ _ ((hQ b).1 hb)]
    push_cast
    rfl
  let y : Fin C.c → R := fun j => ⟨C.y j, C.yR j⟩
  let z : Fin (C.r + C.c) → R := Fin.append x y
  let M : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)}
  have hzx : ∀ i, z (Fin.castAdd C.c i) = x i := fun i => Fin.append_left x y i
  have hzy : ∀ j, z (Fin.natAdd C.r j) = y j := fun j => Fin.append_right x y j
  have hspanK : spanIn R (Subtype.val '' Set.range z) = spanIn R (M ∪ Set.range C.y) := by
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hzx]
        exact Submodule.subset_span (Or.inl ⟨Pi.single i 1, hsQ i, by simp, (hsingle i).symm⟩)
      · rw [hzy]
        exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro f (⟨b, hbQ, hb0, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
          by_contra hc; push Not at hc; exact hb0 (funext hc)
        have hti : (b i).toNat ≠ 0 := by have := (hQ b).1 hbQ i; omega
        obtain ⟨t, ht⟩ : x i ∣ ∏ j, x j ^ (b j).toNat :=
          dvd_trans (dvd_pow_self _ hti) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        rw [hmonoR b hbQ, ht, Subalgebra.coe_mul, mul_comm,
          show (t : K) * (x i : K) = t • (x i : K) from (Subalgebra.smul_def t _).symm]
        refine Submodule.smul_mem _ t (Submodule.subset_span ⟨z (Fin.castAdd C.c i), ⟨_, rfl⟩, ?_⟩)
        rw [hzx]
      · exact Submodule.subset_span ⟨z (Fin.natAdd C.r j), ⟨_, rfl⟩, by rw [hzy]⟩
  have hz : Ideal.span (Set.range z) = maximalIdeal R := by
    ext t
    rw [SncPrincipalIffRegularMonomial.mem_ideal_span_iff_mem_spanIn, SncPrincipalIffRegularMonomial.mem_maximalIdeal_iff_mem_nonUnitsIn, C.maxl, hspanK]
  obtain ⟨a₀, ha₀Q, hint, hrad⟩ := C.bdry
  refine ⟨x, ⟨C.c, y, hz, C.dim⟩, fun i => rfl, fun i => (a₀ i).toNat, fun i => ?_, ?_⟩
  · have ha₀i : 1 ≤ a₀ i := by
      obtain ⟨n, hn⟩ := hint _ (hsQ i)
      have h1 := (hQ _).1 hn i
      by_contra hc
      have h00 : a₀ i = 0 := by have := (hQ _).1 ha₀Q i; omega
      simp [h00] at h1
    show 1 ≤ (a₀ i).toNat
    omega
  · rw [hrad, hmonoR a₀ ha₀Q]

end

section
variable {Λ K₁ : Type u} [CommRing Λ] [Field K₁] [Algebra Λ K₁]

theorem spanIn_spanIn (R : Subalgebra Λ K₁) (S : Set K₁) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem radicalIn_spanIn (R : Subalgebra Λ K₁) (S : Set K₁) : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn
  rw [spanIn_spanIn]

theorem exists_logCoordinates_of_radicalIn_eq (R₁ : Subalgebra Λ K₁) {π₁ π' : Set K₁} (C' : LogCoordinates R₁ π') (hπ' : π' ⊆ R₁)
    (hrad : radicalIn R₁ π₁ = radicalIn R₁ π') (hC' : ∀ a, a ∈ C'.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ C : LogCoordinates R₁ π₁, ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := by
  refine ⟨{ C' with mono := ?_, bdry := ?_ }, hC'⟩
  · intro m hm hm0 hsub
    refine C'.mono m hm hm0 (fun f hf => ?_)
    have hfr : f ∈ radicalIn R₁ π' := ⟨hπ' hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
    rw [← hrad] at hfr
    obtain ⟨hfR, n, hn⟩ := hfr
    obtain ⟨-, k, hk⟩ := BoundaryMonoidPushforward.spanIn_subset_radicalIn hm hsub hn
    exact ⟨hfR, n * k, by rw [pow_mul]; exact hk⟩
  · obtain ⟨a₀, h1, h2, h3⟩ := C'.bdry
    exact ⟨a₀, h1, h2, hrad.trans h3⟩

end

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁]

theorem spanIn_image_spanIn_singleton (R : Subalgebra Λ K) (R₁ : Subalgebra Λ K₁) (hRR : ∀ a ∈ R, algebraMap K K₁ a ∈ R₁) (g : K) :
    spanIn R₁ (algebraMap K K₁ '' spanIn R {g}) = spanIn R₁ {algebraMap K K₁ g} := by
  show ((Submodule.span R₁ (algebraMap K K₁ '' spanIn R {g}) : Submodule R₁ K₁) : Set K₁) =
    ((Submodule.span R₁ {algebraMap K K₁ g} : Submodule R₁ K₁) : Set K₁)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨t, rfl⟩ := SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hf
    rw [map_mul]
    exact (SncPrincipalIffRegularMonomial.mem_spanIn_singleton.2 ⟨⟨_, hRR t t.2⟩, rfl⟩ : _ ∈ spanIn R₁ {algebraMap K K₁ g})
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨g, Submodule.subset_span rfl, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension
