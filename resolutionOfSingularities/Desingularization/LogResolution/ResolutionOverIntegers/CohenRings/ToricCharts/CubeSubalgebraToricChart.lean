import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogCoordinatesUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CubeMonomialCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (SubalgebraToricChart ExistsToricChartOfPrincipal ToricChartBaseChange)
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem div_mem_away {A : Subalgebra Λ K} {a b c d : K} (ha : a ∈ A) (hc : c ∈ A) (hd : b * c = d) (hd0 : d ≠ 0) :
    a / b ∈ away A d := by
  subst hd
  have hb : b ≠ 0 := left_ne_zero_of_mul hd0
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hd0
  have e : a / b = (a * c) * (b * c)⁻¹ := by field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (AwayLocalization.le_away _ _ (A.mul_mem ha hc)) (AwayLocalization.inv_mem_away _ _)

theorem isUnitIn_prod {R : Subalgebra Λ K} {n : ℕ} {b : Fin n → K} (h : ∀ i, IsUnitIn R (b i)) : IsUnitIn R (∏ i, b i) :=
  ⟨prod_mem fun i _ => (h i).1, Finset.prod_ne_zero_iff.2 fun i _ => (h i).2.1, by
    rw [← Finset.prod_inv_distrib]; exact prod_mem fun i _ => (h i).2.2⟩

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ} {ph : Λ →+* Λ}

theorem exists_subalgebraToricChart_span_eq_unitMonomial (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {R : Subalgebra Λ K} {g : K} (hpu : ¬ IsUnit (p : Λ)) (hpt : IsChartPoint R) (hgR : g ∈ R)
    (hpg : (p : K) ∈ spanIn R {g}) (htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {g})
    (C : LogCoordinates R (spanIn R {g})) (hgn : ¬ IsUnitIn R g) :
    ∃ A₁ : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁ ∧ R ∈ spec A₁ ∧ ∃ α : Fin C.r → ℤ,
      Nonempty (SubalgebraToricChart p A₁ C.Q C.e α) ∧ spanIn R {g} = spanIn R {unitMonomial C.e α} := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  obtain ⟨A, hA, hRA⟩ := hpt
  have hloc := (hB.spec_iff.1 hRA).2
  obtain ⟨r, hrR, hpr⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hpg
  obtain ⟨a₁, ha₁, b₁, hb₁, hb₁U, hg1⟩ := hloc.2 g hgR
  obtain ⟨a₂, ha₂, b₂, hb₂, hb₂U, hr2⟩ := hloc.2 r hrR
  choose rt hrt hrte using fun i => (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 (htg i)
  choose ta hta tb htb htbU hrt2 using fun i => hloc.2 (rt i) (hrt i)
  have hD : (∏ i, tb i) ∈ A := prod_mem fun i _ => htb i
  have hDU : IsUnitIn R (∏ i, tb i) := isUnitIn_prod htbU
  have hdA : b₁ * b₂ * ∏ i, tb i ∈ A := A.mul_mem (A.mul_mem hb₁ hb₂) hD
  have hdU : IsUnitIn R (b₁ * b₂ * ∏ i, tb i) := LogRegularLocus.isUnitIn_mul (LogRegularLocus.isUnitIn_mul hb₁U hb₂U) hDU
  set d := b₁ * b₂ * ∏ i, tb i with hd
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hdA hdU.2.1
  have hgA₀ : g ∈ away A d := by
    rw [hg1]; exact div_mem_away ha₁ (A.mul_mem hb₂ hD) (mul_assoc _ _ _).symm hdU.2.1
  have hrA₀ : r ∈ away A d := by
    rw [hr2]; exact div_mem_away ha₂ (A.mul_mem hb₁ hD) (by rw [hd]; ring) hdU.2.1
  have htA₀ : ∀ i, rt i ∈ away A d := by
    intro i
    rw [hrt2 i]
    refine div_mem_away (hta i) (A.mul_mem (A.mul_mem hb₁ hb₂) (prod_mem fun j _ => htb j))
      (c := b₁ * b₂ * ∏ j ∈ Finset.univ.erase i, tb j) ?_ hdU.2.1
    rw [hd, ← Finset.mul_prod_erase Finset.univ tb (Finset.mem_univ i)]; ring
  have hRA₀ : R ∈ spec (away A d) := by rw [hspec₀]; exact ⟨hRA, hdU⟩
  let π : IdealSheaf Λ K := fun R'' => spanIn R'' {g}
  have hpπ : ∀ R'' ∈ spec (away A d), (p : K) ∈ π R'' := by
    intro R'' hR''
    have hle : away A d ≤ R'' := (hB.spec_iff.1 hR'').2.1
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨r, hle hrA₀, hpr⟩
  have htπ : ∀ R'' ∈ spec (away A d), ∀ i, algebraMap Λ K (t i) ∈ π R'' := by
    intro R'' hR'' i
    have hle : away A d ≤ R'' := (hB.spec_iff.1 hR'').2.1
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨rt i, hle (htA₀ i), hrte i⟩
  have h1 : (1 : K) ∉ π R := fun h => hgn (isUnitIn_of_one_mem_radicalIn hgR (one_mem_radicalIn_of_one_mem_spanIn h))
  obtain ⟨s, hsA, hsU, α, ⟨T, -⟩, hprin⟩ := hE p κ red ee mt sb t ph hW K π (away A d) R {g} hpu hA₀ hRA₀
    (Set.finite_singleton g) ⟨Set.singleton_subset_iff.2 hgA₀, fun _ _ => rfl⟩ hpπ htπ h1 ⟨g, rfl⟩ C
  obtain ⟨hA₁, hspec₁⟩ := hB.away_chart hA₀ hsA hsU.2.1
  have hRA₁ : R ∈ spec (away (away A d) s) := by rw [hspec₁]; exact ⟨hRA₀, hsU⟩
  exact ⟨_, hA₁, hRA₁, α, ⟨T⟩, hprin R hRA₁⟩

theorem exists_adjoin_unitMonomial_cube_subalgebraToricChart (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hToricBaseChange : ToricChartBaseChange Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {R A₁ : Subalgebra Λ K} {g u₁ : K} {c₀ r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α : Fin r → ℤ} (hpu : ¬ IsUnit (p : Λ)) (hA₁ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁) (T : SubalgebraToricChart p A₁ Q e α) (hRA₁ : R ∈ spec A₁)
    (huU : IsUnitIn R u₁) (hgu : g = u₁ * unitMonomial e α)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] {μ : K'} (μu : K'ˣ)
    (hμu : (μu : K') = μ) (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤)
    {R' : Subalgebra Λ K'} (hR' : R' ∈ spec (toricExtensionLocalChart R g c₀ μ)) :
    ∃ A' : Subalgebra Λ K', A' = Algebra.adjoin Λ (((mapToExtensionField (K' := K') A₁ : Subalgebra Λ K') : Set K') ∪
        {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (cubeMonoid Q α c₀), f = unitMonomial (cubeMonomials e μu) q}) ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧
      Nonempty (SubalgebraToricChart p A' (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (cubeMonoid Q α c₀)) (cubeMonomials e μu) (Fin.append α 0)) ∧ R' ∈ spec A' := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  have : FaithfulSMul Λ K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  have hmem : ∀ a ∈ Q, unitMonomial e a ∈ A₁ := fun a ha => T.emem a ha
  obtain ⟨hA'ch, ⟨T'⟩, hnorm⟩ := hToricBaseChange p κ red ee mt sb t ph hW K A₁ Q e α hpu hA₁ T 1 K' (fun _ => μu)
    (by rw [algebraicIndependent_unique_type_iff, hμu]; exact htr)
    (by
      have : (Set.range fun _ : Fin 1 => ((μu : K'ˣ) : K')) = {μ} := by
        ext x; simp [hμu, eq_comm]
      rw [this, hadj])
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (cubeMonoid Q α c₀)) (isToric_saturation_cubeMonoid T.toric α c₀) (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (extendByZero_mem_cubeMonoid hq))
    (isInterior_saturation_cubeMonoid T.αint c₀) (cubeMonomials e μu) rfl _ rfl
  refine ⟨_, rfl, hA'ch, ⟨T'⟩, ?_⟩
  have hA'eq := hnorm (cubeMonoid Q α c₀) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _) (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hq)
  rw [adjoin_cube_eq_adjoin_unit_pow_div hmem μu α c₀, hμu] at hA'eq
  rw [hA'eq]
  have h2 := hR'
  unfold toricExtensionLocalChart at h2
  rw [adjoin_pow_div_eq_of_eq_unitIn_mul huU hgu μ c₀] at h2
  exact mem_spec_normalization_adjoin_of_isLocalizationOf hB (isLocalizationOf_mapToExtensionField hloc₁) _ h2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CubeMonomialCharts
