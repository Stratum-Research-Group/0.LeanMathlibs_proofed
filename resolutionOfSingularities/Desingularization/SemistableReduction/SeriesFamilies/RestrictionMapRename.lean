import Desingularization.SemistableReduction.SeriesFamilies.IdealSheafMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isOpenIn_self (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : Desingularization.LogRegularModels.IsOpenSubspace F.X F.X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, _, hRA, hAX⟩ := F.inv R hR
    exact ⟨A, hA, hRA, hAX⟩⟩

theorem preservesCoeffs_composeList_of_isPresentationWordAt (hC : PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : PresentationChain F F.X) {R : Subalgebra k K} (hR : R ∈ F.X)
    {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) : PreservesCoeffs (composeList l).τ (R : Set K) :=
  hSA.word_keeps l R.zero_mem fun p hp => (hC.mapsCoeffsInto_of_isMember c F.var F.inv hR ((hC.word_ok c hR hl).1 p hp)).1

theorem mapsToUnitMultiple_composeList_of_mem_monomials (hC : PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) (hM : NormalizedBlowupModelProperties k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : PresentationChain F F.X) {R : Subalgebra k K}
    (hR : R ∈ F.X) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) :
    MapsToUnitMultiple R (composeList l).τ m :=
  hSA.word_scales l (fun p hp => (hC.mapsCoeffsInto_of_isMember c F.var F.inv hR ((hC.word_ok c hR hl).1 p hp)).1)
    fun p hp => ((hC.pi c (hM.self F).1 (isOpenIn_self F) F.inv).2 R hR p ((hC.word_ok c hR hl).1 p hp)).2 m hm

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) [IsLocalRing z] {σ : Type}

theorem hasUnitCoeff_mul {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (z : Set K) P) (hQ : HasCoeffsIn (z : Set K) Q)
    (hP' : HasUnitCoeff z P) (hQ' : HasUnitCoeff z Q) : HasUnitCoeff z (P * Q) := by
  rw [hasUnitCoeff_iff_reduction_ne_zero z (hasCoeffsIn_mul z hP hQ), reduction_mul z hP hQ]
  exact mul_ne_zero ((hasUnitCoeff_iff_reduction_ne_zero z hP).mp hP') ((hasUnitCoeff_iff_reduction_ne_zero z hQ).mp hQ')

theorem hasUnitCoeff_one : HasUnitCoeff z (1 : MvPowerSeries σ K) :=
  ⟨0, by rw [coeff_zero_eq_constantCoeff, map_one]; exact ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩⟩

theorem hasUnitCoeff_pow {P : MvPowerSeries σ K} (hP : HasCoeffsIn (z : Set K) P) (hP' : HasUnitCoeff z P) (n : ℕ) : HasUnitCoeff z (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasUnitCoeff_one z
  | succ n ih => rw [pow_succ]; exact hasUnitCoeff_mul z (hasCoeffsIn_pow z hP n) hP ih hP'

theorem hasUnitCoeff_prod {ι : Type*} (s : Finset ι) (P : ι → MvPowerSeries σ K) (hP : ∀ i ∈ s, HasCoeffsIn (z : Set K) (P i))
    (hP' : ∀ i ∈ s, HasUnitCoeff z (P i)) : HasUnitCoeff z (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasUnitCoeff_one z
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasUnitCoeff_mul z (hP a (Finset.mem_insert_self a s)) (hasCoeffsIn_prod z s P fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (hP' a (Finset.mem_insert_self a s)) (ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
        fun i hi => hP' i (Finset.mem_insert_of_mem hi))

theorem hasUnitCoeff_of_constantCoeff_eq_one {P : MvPowerSeries σ K} (h : constantCoeff P = 1) : HasUnitCoeff z P :=
  ⟨0, by rw [coeff_zero_eq_constantCoeff, h]; exact ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem prod_C_inv_mul_pow_eq (T : K →ₐ[k] MvPowerSeries σ K) {N : ℕ} (x x' y y' : Fin N → K) (p q : Fin N → ℕ) :
    ∏ i, (C (x i)⁻¹ * T (x i * y i)) ^ p i * (C (x' i)⁻¹ * T (x' i * y' i)) ^ q i =
      C (∏ i, x i ^ p i * x' i ^ q i)⁻¹ * T (∏ i, x i ^ p i * x' i ^ q i) * T (∏ i, y i ^ p i * y' i ^ q i) := by
  rw [← Finset.prod_inv_distrib, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, mul_inv]
  rw [← inv_pow, ← inv_pow, map_pow C, map_pow C]
  ring

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def mapRenameOfRestriction (P : MvPowerSeries σ K) : MvPowerSeries σ' K' := MvPowerSeries.rename e (map ρ.toRingHom (liftCoeffs ξ P))

theorem mapRenameOfRestriction_mul {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (ξ : Set K) P) (hQ : HasCoeffsIn (ξ : Set K) Q) :
    mapRenameOfRestriction ξ ρ e (P * Q) = mapRenameOfRestriction ξ ρ e P * mapRenameOfRestriction ξ ρ e Q := by
  unfold mapRenameOfRestriction; rw [liftCoeffs_mul ξ hP hQ, map_mul, map_mul]

theorem mapRenameOfRestriction_C {c : K} (hc : c ∈ ξ) : mapRenameOfRestriction ξ ρ e (C c : MvPowerSeries σ K) = C (ρ ⟨c, hc⟩) := by
  unfold mapRenameOfRestriction; rw [liftCoeffs_C ξ hc, map_C, rename_C]; rfl

theorem mapRenameToSubalgebra_eq_mapRenameOfRestriction (z : Subalgebra k K) (z' : Subalgebra k K') (hzξ : z ≤ ξ) (ψ : z →+* z')
    (hψ : ∀ s : z, (ψ s : K') = ρ ⟨s, hzξ s.2⟩) {P : MvPowerSeries σ K} (hP : HasCoeffsIn (z : Set K) P) :
    mapRenameToSubalgebra z z' ψ e P = mapRenameOfRestriction ξ ρ e P := by
  unfold mapRenameToSubalgebra mapRenameOfRestriction
  rw [← rename_map, map_map]
  congr 1
  ext d
  rw [coeff_map, coeff_map, coeff_liftCoeffs z P d (hP d), coeff_liftCoeffs ξ P d (hzξ (hP d))]
  exact hψ _

theorem exists_embDomain_eq (e : σ ≃ σ') (d' : σ' →₀ ℕ) : ∃ d, Finsupp.embDomain e.toEmbedding d = d' :=
  ⟨Finsupp.equivMapDomain e.symm d', by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    simp⟩

theorem embDomain_eq_equivMapDomain (e : σ ≃ σ') (d : σ →₀ ℕ) : Finsupp.embDomain e.toEmbedding d = Finsupp.equivMapDomain e d := by
  rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]; rfl

theorem mapRenameOfRestriction_apply_eq_of_coeff (e : σ ≃ σ') (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ' K') (f : ξ)
    (h : ∀ d, ∃ h : coeff d (τ f) ∈ ξ, coeff (Finsupp.equivMapDomain e d) (τ' (ρ f)) = ρ ⟨_, h⟩) :
    mapRenameOfRestriction ξ ρ e.toEmbedding (τ f) = τ' (ρ f) := by
  ext d'
  obtain ⟨d, rfl⟩ := exists_embDomain_eq e d'
  obtain ⟨hd, hd'⟩ := h d
  unfold mapRenameOfRestriction
  rw [coeff_embDomain_rename, coeff_map, coeff_liftCoeffs ξ _ d hd, embDomain_eq_equivMapDomain, hd']
  rfl

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
