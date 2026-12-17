import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.QuotientByHomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial IsLocalRing
open scoped BigOperators
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_monomial_generator_of_isStrictNormalCrossingsPrincipal (π : IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R] [IsNoetherianRing R]
    (hπsub : π R ⊆ R) (h : IsStrictNormalCrossingsPrincipal π R) :
    IsRegularLocalRing R ∧ ∃ (s : ℕ) (x : Fin s → R) (α : Fin s → ℕ),
      IsPartOfRegularSystemOfParameters x ∧ (∀ l, 1 ≤ α l) ∧ π R = spanIn R {((∏ l, x l ^ α l : R) : K)} := by
  classical
  obtain ⟨⟨C, hC⟩, g, hg⟩ := h
  have hreg : IsRegularLocalRing R :=
    MonomialDegreeIdeal.isRegularLocalRing (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hC)) (MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hC) (MonomialDegreeIdeal.span_maximalIdealGenerators C hC) C.dim
  have hgπ : g ∈ π R := by rw [hg]; exact Submodule.subset_span rfl
  have hgR : g ∈ R := hπsub hgπ
  have hg0 : g ≠ 0 := by
    intro h0
    obtain ⟨a₀, ha₀Q, -, hrad⟩ := C.bdry
    have hm : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ radicalIn R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} :=
      ⟨C.mem _ ha₀Q, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    rw [← hrad] at hm
    obtain ⟨-, n, hn⟩ := hm
    have hπ0 : ∀ f ∈ π R, f = 0 := by
      intro f hf
      rw [hg, h0, mem_spanIn_singleton] at hf
      obtain ⟨t, ht⟩ := hf
      simpa using ht
    have hbot : (Submodule.span R (π R) : Submodule R K) = ⊥ := Submodule.span_eq_bot.2 hπ0
    have hn' : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ^ n = 0 := by
      have : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ^ n ∈ (Submodule.span R (π R) : Submodule R K) := hn
      rw [hbot] at this
      exact (Submodule.mem_bot R).1 this
    rw [← Units.val_pow_eq_pow_val] at hn'
    exact Units.ne_zero _ hn'
  obtain ⟨a, haQ, u, hu, hgu⟩ :=
    C.mono g hgR hg0 (fun f hf => ⟨hπsub hf, 1, by rw [pow_one, ← hg]; exact hf⟩)
  have hQ : ∀ b, b ∈ C.Q ↔ ∀ i, 0 ≤ b i := hC
  have hsQ : ∀ i, (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q := fun i =>
    (hQ _).2 (fun j => by by_cases h : j = i <;> simp [h])
  have hsingle : ∀ i, ((∏ j, C.e j ^ (Pi.single i 1 : Fin C.r → ℤ) j : Kˣ) : K) = C.e i := by
    intro i
    rw [coe_prod_zpow_eq_prod_pow_toNat _ _ ((hQ _).1 (hsQ i)),
      Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
    simp
  let x : Fin C.r → R := fun i => ⟨C.e i, hsingle i ▸ C.mem _ (hsQ i)⟩
  have hmonoR : ∀ b ∈ C.Q, ((∏ i, C.e i ^ b i : Kˣ) : K) = ((∏ i, x i ^ (b i).toNat : R) : K) := by
    intro b hb
    rw [coe_prod_zpow_eq_prod_pow_toNat _ _ ((hQ b).1 hb)]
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
    rw [mem_ideal_span_iff_mem_spanIn, mem_maximalIdeal_iff_mem_nonUnitsIn, C.maxl, hspanK]
  have hxm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hlin := Desingularization.LogResolution.ExistenceOfResolution.StrictNormalCrossings.RegularSystemOfParameters.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hz C.dim hxm
  have hxm' : ∀ i, x i ∈ maximalIdeal R := fun i => hzx i ▸ hxm (Fin.castAdd C.c i)
  have hpart : IsPartOfRegularSystemOfParameters x := by
    refine ⟨hxm', ?_⟩
    convert hlin.comp (Fin.castAdd C.c) (Fin.castAdd_injective _ _) using 1
    funext i
    exact congrArg _ (Subtype.ext (hzx i).symm)
  obtain ⟨hp, hnd⟩ := prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x hpart
  let α : Fin C.r → ℕ := fun i => (a i).toNat
  have hπeq : π R = spanIn R {((∏ l, x l ^ α l : R) : K)} := by
    refine hg.trans ?_
    rw [hgu, spanIn_singleton_unit_mul hu, hmonoR a haQ]
  refine ⟨hreg, C.r, x, α, hpart, ?_, hπeq⟩
  intro i
  by_contra hlt
  have hαi : α i = 0 := by omega
  obtain ⟨a₀, ha₀Q, hint, hrad⟩ := C.bdry
  have ha₀i : 1 ≤ a₀ i := by
    obtain ⟨n, hn⟩ := hint _ (hsQ i)
    have h1 := (hQ _).1 hn i
    by_contra hc
    have h00 : a₀ i = 0 := by have := (hQ _).1 ha₀Q i; omega
    simp [h00] at h1
  have hgrad : g ∈ radicalIn R (π R) := ⟨hgR, 1, by rw [pow_one]; exact Submodule.subset_span hgπ⟩
  rw [hrad] at hgrad
  obtain ⟨-, n, hn⟩ := hgrad
  rw [hmonoR a₀ ha₀Q, mem_spanIn_singleton] at hn
  obtain ⟨t, ht⟩ := hn
  let gR : R := ⟨g, hgR⟩
  let uR : R := ⟨u, hu.1⟩
  have huR : IsUnit uR := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit uR).1 hu
  have hgR' : gR = uR * ∏ l, x l ^ α l := Subtype.ext (by rw [Subalgebra.coe_mul, ← hmonoR a haQ]; exact hgu)
  have hgn : gR ^ n = t * ∏ l, x l ^ (a₀ l).toNat := Subtype.ext (by
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow]; exact ht)
  have hdvd : x i ∣ gR ^ n := by
    rw [hgn]
    exact Dvd.dvd.mul_left (dvd_trans (dvd_pow_self _ (by omega))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) t
  rw [hgR', mul_pow] at hdvd
  rcases (hp i).dvd_or_dvd hdvd with h2 | h2
  · exact (hp i).not_isUnit (isUnit_of_dvd_unit h2 (huR.pow n))
  · obtain ⟨j, -, hj⟩ := ((hp i).dvd_finsetProd_iff _).1 ((hp i).dvd_of_dvd_pow h2)
    have hαj : α j ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hj; exact (hp i).not_isUnit (isUnit_of_dvd_one hj)
    have hij : i ≠ j := by rintro rfl; exact hαj hαi
    exact hnd i j hij ((hp i).dvd_of_dvd_pow hj)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
