import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CubeSubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ChartAxiomsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocalToricFormAtBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToricExtensionLocalChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
  Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CubeMonomialCharts
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ} {ph : Λ →+* Λ}

theorem CubeMonomialCharts.isLocalToricForm_of_subalgebraToricChart (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hM : ToricChartMonomialProperties Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {A' A₁ B₀ : Subalgebra Λ K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α : Fin r → ℤ} (hpu : ¬ IsUnit (p : Λ)) (T : SubalgebraToricChart p A' Q e α)
    (hA' : A' = Algebra.adjoin Λ ((A₁ : Set K) ∪ {f | ∃ q ∈ Q, f = unitMonomial e q}))
    (hA₁B : A₁ ≤ B₀) {π' : IdealSheaf Λ K} {R' : Subalgebra Λ K} (hR' : R' ∈ spec A')
    (hπ' : π' R' = spanIn R' {unitMonomial e α}) : IsLocalToricForm B₀ (Set.range fun i => (e i : K)) π' R' := by
  obtain ⟨P, hP, rfl⟩ := hR'
  have hA'R : A' ≤ localizationAt A' P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA'C : A' ≤ adjoinLaurentMonomials B₀ (Set.range fun i => (e i : K)) (localizationAt A' P) := by
    intro x hx
    rw [hA'] at hx
    refine (Algebra.adjoin_le (Set.union_subset ?_ ?_)) hx
    · intro a ha
      exact Algebra.subset_adjoin (Or.inl (hA₁B ha))
    · rintro _ ⟨q, hq, rfl⟩
      refine Algebra.subset_adjoin (Or.inr ⟨unitMonomial_mem_laurentMonomials e q, hA'R ?_⟩)
      rw [hA']; exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  refine ⟨fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := (LaurentAdjoin.mem_localizationAt_iff hP).1 hf
    exact ⟨a, hA'C a.2, b, hA'C b.2, LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hb, rfl⟩
  · obtain ⟨hmR, hm0, hmrad⟩ := hm
    have hmem : unitMonomial e α ∈ π' (localizationAt A' P) := by
      rw [hπ']; exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hmrad hmem
    obtain ⟨c, hce⟩ := Submodule.mem_span_singleton.1 hn
    have hdiv : unitMonomial e (n • α) / m ∈ localizationAt A' P := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_nsmul, ← hce]
      rw [Submonoid.smul_def, smul_eq_mul, mul_div_assoc, div_self hm0, mul_one]; exact c.2
    obtain ⟨q, -, u, hu, rfl⟩ := (hM p κ red ee mt sb t ph hW K A' Q e α hpu T (localizationAt A' P) ⟨P, hP, rfl⟩).2.2.1
      m hmR hm0 ⟨n, hdiv⟩
    exact ⟨u, unitMonomial e q, hu, unitMonomial_mem_laurentMonomials e q, rfl⟩

theorem cubeChartIsLocalToricFormAtBoundary_of_toricChart (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hM : ToricChartMonomialProperties Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.CubeChartIsLocalToricFormAtBoundary Λ t := by
  intro K _ _ _ R g c₀ q hq hqu hpt hgR hpg htg _ hC hgn K' _ _ _ _ μ htr hadj R' hR' hdom π₀ hπ π' hπ'
  obtain rfl := ToricChartStructure.eq_of_prime_of_not_isUnit_natCast hW hq hqu
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  have : FaithfulSMul Λ K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨C⟩ := hC
  obtain ⟨A₁, hA₁, hRA₁, α, ⟨T⟩, hsp⟩ := exists_subalgebraToricChart_span_eq_unitMonomial hW hE hqu hpt hgR hpg htg C hgn
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  obtain ⟨u₁, hu₁, hgu⟩ : ∃ u₁ ∈ R, g = u₁ * unitMonomial C.e α := by
    have : g ∈ spanIn R {g} := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul g).symm⟩
    rw [hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  obtain ⟨u₂, hu₂, hαu⟩ : ∃ u₂ ∈ R, unitMonomial C.e α = u₂ * g := by
    have : unitMonomial C.e α ∈ spanIn R {unitMonomial C.e α} :=
      (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul _).symm⟩
    rw [← hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  have hg0 : g ≠ 0 := by
    intro h0; exact unitMonomial_ne_zero C.e α (by rw [hαu, h0, mul_zero])
  have hu12 : u₁ * u₂ = 1 := by
    have : g = (u₁ * u₂) * g := by rw [mul_assoc, ← hαu, ← hgu]
    exact mul_right_cancel₀ hg0 (this.symm.trans (one_mul g).symm)
  have huU : IsUnitIn R u₁ := ⟨hu₁, left_ne_zero_of_mul_eq_one hu12,
    by rw [inv_eq_of_mul_eq_one_right hu12]; exact hu₂⟩
  have hμ0 : μ ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  set μu : K'ˣ := Units.mk0 μ hμ0 with hμu
  have hμuv : (μu : K') = μ := rfl
  obtain ⟨A', hA'def, hA'ch, ⟨T'⟩, hR'A'⟩ := exists_adjoin_unitMonomial_cube_subalgebraToricChart hW hToricBaseChange hqu hA₁ T hRA₁ huU hgu μu rfl htr hadj hR'
  refine ⟨⟨A', hA'ch, hR'A'⟩, ?_⟩
  have hle : R.map (IsScalarTower.toAlgHom Λ K K') ≤ R' := by
    rintro _ ⟨x, hx, rfl⟩; exact hdom.1 hx
  have hx : unitMonomial (cubeMonomials C.e μu) (Fin.append α 0) = algebraMap K K' (unitMonomial C.e α) := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
  have huR' : IsUnitIn R' (algebraMap K K' u₁) := ⟨hdom.1 huU.1, by simpa using huU.2.1, by
    rw [← map_inv₀]; exact hdom.1 huU.2.2⟩
  have hπ'' : π' R' = spanIn R' {unitMonomial (cubeMonomials C.e μu) (Fin.append α 0)} := by
    rw [hπ', hx]
    exact spanIn_singleton_eq_of_eq_unit_mul huR' ((congrArg (algebraMap K K') hgu).trans (map_mul _ _ _))
  have hA₁B : mapToExtensionField (K' := K') A₁ ≤ R.map (IsScalarTower.toAlgHom Λ K K') := Subalgebra.map_mono hloc₁.1
  have hloc2 := CubeMonomialCharts.isLocalToricForm_of_subalgebraToricChart hW hM hqu T' hA'def hA₁B hR'A' hπ''
  have hπα : π₀ R = spanIn R {unitMonomial C.e α} := hπ.trans hsp
  have hsplit0 := exists_isUnitIn_mul_laurentMonomial_of_unit (fun q hq => C.mem q hq) C.gen T.αint hπα (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.isLocalToricForm_self π₀ R)
  refine isLocalToricFormTrans Λ K' (fun S => (S : Set K')) π' _ _ R' _ _ hle (fun x hx => isUnitIn_of_le hle hx)
    (isLocalToricForm_self_of_eq_top _ _) ?_ hloc2
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨u, χ, hu, hχ, he⟩ := hsplit0 _ ⟨j, rfl⟩
    refine ⟨IsScalarTower.toAlgHom Λ K K' u, IsScalarTower.toAlgHom Λ K K' χ,
      ⟨⟨u, hu.1, rfl⟩, by simpa using hu.2.1, ⟨u⁻¹, hu.2.2, by simp⟩⟩,
      mem_laurentMonomials_of_subset Set.subset_union_left (map_mem_laurentMonomials (IsScalarTower.toAlgHom Λ K K').toRingHom hχ), ?_⟩
    have : ((cubeMonomials C.e μu (Fin.castAdd 1 j) : K'ˣ) : K') = algebraMap K K' (C.e j) := by
      simp [cubeMonomials, Fin.append_left]
    simp only [this, he, map_mul]
    rfl
  · refine ⟨1, μ, isUnitIn_one _, mem_laurentMonomials_of_mem_closure (Submonoid.subset_closure (Or.inr rfl)), ?_⟩
    have : ((cubeMonomials C.e μu (Fin.natAdd C.r j) : K'ˣ) : K') = μ := by
      simp [cubeMonomials, Fin.append_right, hμuv]
    simp only [this, one_mul]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
