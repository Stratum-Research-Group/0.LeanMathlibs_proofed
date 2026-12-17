import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ProductToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricLogCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.GaussPointDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (ExistsToricChartOfPrincipal ToricChartBaseChange ToricChartIsLogRegular SubalgebraToricChart)

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem laurentExtension_mono {K' : Type u} [Field K'] [Algebra k K'] (φ : K →ₐ[k] K') (θ : Fin j → K') {A B : Subalgebra k K}
    (h : A ≤ B) : laurentExtension φ θ A ≤ laurentExtension φ θ B :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.union_subset_union_left _ (Set.image_mono h)))

theorem one_mem_radicalIn_of_isUnitIn {R : Subalgebra k K} {g : K} (hU : IsUnitIn R g) : (1 : K) ∈ radicalIn R {g} := by
  refine ⟨R.one_mem, 1, ?_⟩
  have h := Submodule.smul_mem (Submodule.span R {g}) (⟨g⁻¹, hU.2.2⟩ : R)
    (Submodule.subset_span (Set.mem_singleton g))
  rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hU.2.1] at h
  rw [pow_one]; exact h
end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee m : ℕ} {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ}

theorem isLogRegular_extendBoundary_of_one_not_mem (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hTG : ToricChartIsLogRegular Λ) {K K' : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
    [FaithfulSMul Λ K'] {j : ℕ} {φ : K →ₐ[Λ] K'} {θ : Fin j → K'} (hL : IsRationalFunctionExtension φ θ) {π : IdealSheaf Λ K}
    {A : Subalgebra Λ K} {S : Set K} {p' : ℕ} (hp : p'.Prime) (hpu : ¬ IsUnit (p' : Λ)) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hGen : IsGeneratedOn A π S) (hpπ : ∀ R ∈ spec A, (p' : K) ∈ π R)
    (htπ : ∀ R ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R) {R : Subalgebra Λ K} (hR : R ∈ spec A)
    {R' : Subalgebra Λ K'} (hR' : R' ∈ spec (laurentExtension φ θ A)) (hlo : IsLocalOver φ R' R) (hG : IsLogRegular π R)
    (hPS : IsPrincipalAt π R ∨ IsSncAt π R) (h1 : (1 : K) ∉ π R) : IsLogRegular (extendBoundary φ S) R' := by
  have hBa : ChartAxioms Λ := chartAxioms_of_frobeniusLiftBase hB
  obtain ⟨hNA, -, -, -⟩ := hBa.chart hA
  obtain ⟨T, hTS, hTf, hTspan⟩ := hBa.fin_span hNA hGen.1
  have hGenT : IsGeneratedOn A π T := by
    refine ⟨hTS.trans hGen.1, fun R0 hR0 => ?_⟩
    have hAR0 : A ≤ R0 := (hBa.spec_iff.1 hR0).2.1
    rw [hGen.2 R0 hR0]
    apply Set.Subset.antisymm
    · show (Submodule.span R0 S : Set K) ⊆ Submodule.span R0 T
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      intro x hx
      have hx' : x ∈ spanIn A T := by rw [hTspan]; exact Submodule.subset_span hx
      exact ToricResolution.OrderLattice.spanIn_mono_subalgebra hAR0 hx'
    · exact Submodule.span_mono hTS
  set C := hG.some
  obtain ⟨s, hsA, hsU, d, W, α, hLC⟩ :=
    hasToricLogCharts_toricChartStructure hB hE K π A R hA hR ⟨T, hTf, hGenT⟩ ⟨p', hp, hpu, hpπ⟩ htπ hPS h1 C
  obtain ⟨hAs, -, -, -, hok, -, -, -, hrad⟩ := hLC
  obtain ⟨p'', hp'', hpu'', ⟨T'⟩⟩ := hok
  obtain rfl := eq_of_prime_of_not_isUnit_natCast hB hp'' hpu''
  have hrad' : ∀ R₀ ∈ spec (away A s), radicalIn R₀ (π R₀) = radicalIn R₀ {unitMonomial C.e α} := hrad
  have hspecAs := (hBa.away_chart hA hsA hsU.2.1).2
  have hRs : R ∈ spec (away A s) := by rw [hspecAs]; exact ⟨hR, hsU⟩
  have hAsR : away A s ≤ R := (hBa.spec_iff.1 hRs).2.1
  have hAAs : A ≤ away A s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hem : ∀ q ∈ C.Q, unitMonomial C.e q ∈ away A s := T'.emem
  let _ : Algebra K K' := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Λ K K' := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have hφ : ∀ x, φ x = algebraMap K K' x := fun x => rfl
  let tt : Fin j → K'ˣ := fun i => Units.mk0 (θ i) (hL.1 i)
  have hind : AlgebraicIndependent K (fun i => (tt i : K')) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro q hq
    exact hL.2.1 q hq
  have htop : IntermediateField.adjoin K (Set.range fun i => (tt i : K')) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hpol : ∀ a : MvPolynomial (Fin j) K, a.eval₂ (φ : K →+* K') θ ∈
        IntermediateField.adjoin K (Set.range fun i => (tt i : K')) := by
      intro a
      apply IntermediateField.algebra_adjoin_le_adjoin K
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨a, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := hL.2.2 x
    exact div_mem (hpol a) (hpol b)
  obtain ⟨-, ⟨T''⟩, -⟩ := hToricBaseChange p'' κ red ee m sb t ph hB K (away A s) C.Q C.e α hpu'' hAs T' j K' tt hind htop
    (prodFullLattice C.Q j) (isToric_prodFullLattice T'.toric) (fun q hq => append_mem_prodFullLattice hq 0) (isInterior_prodFullLattice_append T'.αint) _ rfl
    (adjoinProdChart (away A s) C.Q C.e tt) rfl
  have hsp' := hBa.spec_iff.1 hR'
  have hθR : ∀ i, θ i ∈ R' ∧ (θ i)⁻¹ ∈ R' := fun i =>
    ⟨hsp'.2.1 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))),
     hsp'.2.1 (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩
  have hR'A' : R' ∈ spec (adjoinProdChart (away A s) C.Q C.e tt) := by
    refine hBa.mid hR' ((laurentExtension_mono φ θ hAAs).trans (laurentExtension_le_adjoinProdChart (t := tt) hφ)) ?_
    exact adjoinProdChart_le hem (fun b hb => hlo.1 b (hAsR hb)) (fun i => (hθR i).1) (fun i => (hθR i).2)
  have hα' : unitMonomial (Fin.append (fun i => Units.map (algebraMap K K' : K →* K') (C.e i)) tt) (Fin.append α 0) =
      φ (unitMonomial C.e α) := by
    rw [unitMonomial_append, unitMonomial_zero, mul_one]; rfl
  have hradA : ∀ R'' ∈ spec (adjoinProdChart (away A s) C.Q C.e tt), radicalIn R'' (extendBoundary φ S R'') =
      radicalIn R'' {unitMonomial (Fin.append (fun i => Units.map (algebraMap K K' : K →* K') (C.e i)) tt) (Fin.append α 0)} := by
    intro R'' hR''
    have hs'' := hBa.spec_iff.1 hR''
    rw [hα']
    refine radicalIn_spanIn_image_eq_of_isLocalSubalgebra hBa φ (fun x hx => hAAs (hGen.1 hx)) (hem α T'.αint.1) (fun R0 hR0 => ?_) hs''.1
      (fun b hb => hs''.2.1 (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩))))
    have hR0A : R0 ∈ spec A := by rw [hspecAs] at hR0; exact hR0.1
    rw [← hGen.2 R0 hR0A]; exact hrad' R0 hR0
  have hnon : unitMonomial C.e α ∈ nonUnitsIn R := by
    refine ⟨hAsR (hem α T'.αint.1), fun hU => h1 ?_⟩
    have h1r := one_mem_radicalIn_of_isUnitIn hU
    rw [← hrad' R hRs] at h1r
    obtain ⟨-, n, hn⟩ := h1r
    rw [one_pow, hGen.2 R hR] at hn
    rw [hGen.2 R hR]
    unfold spanIn at hn ⊢
    rwa [Submodule.span_eq] at hn
  have hnon' := hlo.2 _ hnon
  rw [← hα'] at hnon'
  obtain ⟨C', -⟩ := hTG p'' κ red ee m sb t ph hB K' (extendBoundary φ S) (adjoinProdChart (away A s) C.Q C.e tt) (prodFullLattice C.Q j) _
    (Fin.append α 0) hpu'' T'' hradA R' hR'A' hnon'
  exact ⟨C'⟩

theorem isLogRegular_extendBoundary_laurentExtension (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hTG : ToricChartIsLogRegular Λ) (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
    [FaithfulSMul Λ K'] (j : ℕ) (φ : K →ₐ[Λ] K') (θ : Fin j → K') :
    IsRationalFunctionExtension φ θ →
    ∀ (π : IdealSheaf Λ K) (A : Subalgebra Λ K) (S : Set K) (p' : ℕ), p'.Prime → ¬ IsUnit (p' : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A →
    IsGeneratedOn A π S → (∀ R ∈ spec A, (p' : K) ∈ π R) → (∀ R ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R) →
    ∀ R ∈ spec A, ∀ R' ∈ spec (laurentExtension φ θ A), IsLocalOver φ R' R → IsLogRegular π R → (IsPrincipalAt π R ∨ IsSncAt π R) →
      IsLogRegular (extendBoundary φ S) R' := by
  intro hL π A S p' hp hpu hA hGen hpπ htπ R hR R' hR' hlo hG hPS
  by_cases h1 : (1 : K) ∈ π R
  · have := hB.noeth
    exact isLogRegular_extendBoundary_of_one_mem (chartAxioms_of_isNoetherianRing Λ) hL hA hGen hR hR' hlo hG h1
  · exact isLogRegular_extendBoundary_of_one_not_mem hB hE hToricBaseChange hTG hL hp hpu hA hGen hpπ htπ hR hR' hlo hG hPS h1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.GaussPointDescent
