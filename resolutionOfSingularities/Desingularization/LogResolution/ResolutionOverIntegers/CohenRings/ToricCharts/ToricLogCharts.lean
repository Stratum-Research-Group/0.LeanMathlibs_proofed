import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.PrincipalOpenNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartFaceIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartComponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (toricChartStructure SubalgebraToricChart ExistsToricChartOfPrincipal)
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee m : ℕ} {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ}

theorem mul_mem_spanIn {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {T : Set K} {c x : K} (hc : c ∈ R)
    (hx : x ∈ spanIn R T) : c * x ∈ spanIn R T := by
  unfold spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  exact Submodule.smul_mem _ (⟨c, hc⟩ : R) hx

theorem exists_generator_of_isPrincipalAt_or_isSncAt (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {π : IdealSheaf Λ K} {A R : Subalgebra Λ K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR : R ∈ spec A) (hπR : π R ⊆ R)
    (hPS : IsPrincipalAt π R ∨ IsSncAt π R) : ∃ g ∈ A, π R ⊆ spanIn R {g} ∧ g ∈ radicalIn R (π R) := by
  have hBa := chartAxioms_of_frobeniusLiftBase hB
  have := hB.noeth
  obtain ⟨g, hgR, hπg, hgrad⟩ : ∃ g ∈ R, π R ⊆ spanIn R {g} ∧ g ∈ radicalIn R (π R) := by
    rcases hPS with ⟨g, hg⟩ | hs
    · have hgπ : g ∈ π R := by
        rw [hg]
        exact Submodule.subset_span rfl
      exact ⟨g, hπR hgπ, fun x hx => by rw [← hg]; exact hx, subset_radicalIn hπR hgπ⟩
    · obtain ⟨g, hg⟩ := exists_radicalIn_eq_spanIn_singleton_of_isSncAt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.monomialIdealIntersectColonPrime_of_isNoetherianRing Λ) ⟨A, hA, hR⟩ hs
      have hgr : g ∈ radicalIn R (π R) := by
        rw [hg]
        exact Submodule.subset_span rfl
      exact ⟨g, radicalIn_subset hgr, fun x hx => by rw [← hg]; exact subset_radicalIn hπR hx, hgr⟩
  obtain ⟨a, haA, b, hbA, hbU, hgab⟩ := (hBa.spec_iff.1 hR).2.2 g hgR
  have hb0 : b ≠ 0 := hbU.2.1
  have hab : a = b * g := by
    rw [hgab]
    field_simp
  have hga : g ∈ spanIn R {a} := by
    have e : g = b⁻¹ * a := by rw [hab, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
    rw [e]
    exact mul_mem_spanIn hbU.2.2 (Submodule.subset_span rfl)
  refine ⟨a, haA, fun x hx => ?_, ?_⟩
  · have hx' := hπg hx
    unfold spanIn at hx' ⊢
    rw [SetLike.mem_coe] at hx' ⊢
    exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 hga)) hx'
  · rw [hab, ← spanIn_radicalIn R (π R)]
    exact mul_mem_spanIn hbU.1 (Submodule.subset_span hgrad)

theorem hasToricLogCharts_toricChartStructure (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.HasToricLogCharts Λ t (toricChartStructure Λ) := by
  intro K _ _ _ π A R hA hR ⟨S, hSf, hg⟩ ⟨p', hp', hpu, hpπ⟩ htπ hPS h1 C
  obtain rfl := (eq_of_prime_of_not_isUnit_natCast hB hp' hpu).symm
  have := hB.noeth
  have hBa := chartAxioms_of_frobeniusLiftBase hB
  have hπsub : ∀ R' ∈ spec A, π R' ⊆ R' := fun R' hR' => by
    rw [hg.2 R' hR']
    exact spanIn_subset fun x hx => (hBa.spec_iff.1 hR').2.1 (hg.1 hx)
  obtain ⟨g, hgA, hπg, hgrad⟩ := exists_generator_of_isPrincipalAt_or_isSncAt hB hA hR (hπsub R hR) hPS
  have hradS : ∀ R' ∈ spec A, radicalIn R' (π R') = radicalIn R' S := fun R' hR' => by rw [hg.2 R' hR', radicalIn_spanIn]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, g ^ n ∈ spanIn R S := by
    have h := hgrad
    rw [hradS R hR] at h
    exact h.2
  have hN : HasPrincipalOpenNeighborhood A R (fun R' => ((p : K) ∈ spanIn R' {g} ∧ ∀ i, algebraMap Λ K (t i) ∈ spanIn R' {g}) ∧
      (∀ x ∈ S, x ∈ spanIn R' {g}) ∧ g ^ n ∈ spanIn R' S) :=
    HasPrincipalOpenNeighborhood.and hBa (HasPrincipalOpenNeighborhood.and hBa (HasPrincipalOpenNeighborhood.mem_spanIn hBa hR (hπg (hpπ R hR)))
      (HasPrincipalOpenNeighborhood.forall_of_fintype hBa _ fun i => HasPrincipalOpenNeighborhood.mem_spanIn hBa hR (hπg (htπ R hR i))))
      (HasPrincipalOpenNeighborhood.and hBa (HasPrincipalOpenNeighborhood.forall_mem_of_finite hBa hSf _ fun x hx => HasPrincipalOpenNeighborhood.mem_spanIn hBa hR (hπg (by
          rw [hg.2 R hR]; exact Submodule.subset_span hx)))
        (HasPrincipalOpenNeighborhood.mem_spanIn hBa hR hn))
  obtain ⟨s₀, hs₀A, hs₀U, hN⟩ := hN
  have hradN : ∀ R' ∈ spec A, IsUnitIn R' s₀ → radicalIn R' (π R') = radicalIn R' {g} := by
    intro R' hR' hu
    obtain ⟨-, hS', hn'⟩ := hN R' hR' hu
    have hgR' : g ∈ R' := (hBa.spec_iff.1 hR').2.1 hgA
    rw [hradS R' hR']
    exact Set.Subset.antisymm ((radicalIn_mono hS').trans (radicalIn_spanIn R' {g}).subset)
      ((radicalIn_mono (Set.singleton_subset_iff.2 (show g ∈ radicalIn R' S from ⟨hgR', n, hn'⟩))).trans
        (radicalIn_idem R' S).subset)
  obtain ⟨hA₁, hspec₁⟩ := hBa.away_chart hA hs₀A hs₀U.2.1
  have hRA₁ : R ∈ spec (away A s₀) := by
    rw [hspec₁]
    exact ⟨hR, hs₀U⟩
  have hgA₁ : g ∈ away A s₀ := Algebra.subset_adjoin (Or.inl hgA)
  let π' : IdealSheaf Λ K := fun R' => spanIn R' {g}
  have hradR : radicalIn R (π R) = radicalIn R (π' R) := by
    show radicalIn R (π R) = radicalIn R (spanIn R {g})
    rw [radicalIn_spanIn]
    exact hradN R hR hs₀U
  have h1' : (1 : K) ∉ π' R := by
    intro h1g
    apply h1
    have h1r : (1 : K) ∈ radicalIn R (π R) := by
      rw [hradR]
      exact ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1g⟩
    rw [hradS R hR] at h1r
    obtain ⟨-, k, hk⟩ := h1r
    rw [one_pow, ← hg.2 R hR] at hk
    exact hk
  let C' : LogCoordinates R (π' R) := logCoordOfRadicalEq (hπsub R hR) hradR C
  obtain ⟨s, hsA₁, hsU, α, ⟨T, -⟩, hπ'⟩ := hE p κ red ee m sb t ph hB K π' (away A s₀) R {g} hpu hA₁ hRA₁
    (Set.finite_singleton g) ⟨Set.singleton_subset_iff.2 hgA₁, fun R' _ => rfl⟩
    (fun R' hR' => by rw [hspec₁] at hR'; exact (hN R' hR'.1 hR'.2).1.1)
    (fun R' hR' i => by rw [hspec₁] at hR'; exact (hN R' hR'.1 hR'.2).1.2 i)
    h1' ⟨g, rfl⟩ C'
  obtain ⟨k, hk, heq⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_away_away_eq hs₀A hsA₁ hs₀U.2.1 hsU.2.1
  refine ⟨s₀ * (s₀ ^ k * s), A.mul_mem hs₀A hk, isUnitIn_mul hs₀U (isUnitIn_mul (isUnitIn_pow hs₀U k) hsU), 0,
    Fin.elim0, α, ?_⟩
  rw [← heq]
  obtain ⟨hA₂, hspec₂⟩ := hBa.away_chart hA₁ hsA₁ hsU.2.1
  refine ⟨hA₂, C.fg, C.sat, C.gen, ⟨p, Fact.out, hpu, ⟨T⟩⟩, fun a ha => T.emem a ha, T.αint.1, T.αint.2,
    fun R'' hR'' => ?_⟩
  have hR''1 : R'' ∈ spec (away A s₀) := by
    rw [hspec₂] at hR''
    exact hR''.1
  have hR''0 : R'' ∈ spec A ∧ IsUnitIn R'' s₀ := by
    rw [hspec₁] at hR''1
    exact hR''1
  rw [hradN R'' hR''0.1 hR''0.2, ← radicalIn_spanIn R'' {g}]
  show radicalIn R'' (π' R'') = _
  rw [hπ' R'' hR'']
  exact radicalIn_spanIn R'' _

theorem chartProperties_toricChartStructure (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties Λ)
    (hTG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular Λ) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange Λ) (hE : ExistsToricChartOfPrincipal Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.HasToricLogCharts Λ t (toricChartStructure Λ) ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart Λ (toricChartStructure Λ) ∧
      LogChartComponentsAreFacets Λ (toricChartStructure Λ) ∧ LogChartFaceIsUnitFace Λ (toricChartStructure Λ) ∧ LogChartMonomialBlowupChart Λ (toricChartStructure Λ) ∧ LogChartSaturatedBaseChange Λ (toricChartStructure Λ) :=
  ⟨hasToricLogCharts_toricChartStructure hB hE, existsLogCoordOfLogChart_toricChartStructure hB hTG,
    logChartComponentsAreFacets_toricChartStructure hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartComponents_of_monomial_logRegular Λ hM hTG),
    logChartFaceIsUnitFace_toricChartStructure hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartFaceIdealIsPrime_of_monomialProperties Λ hM) hM,
    logChartMonomialBlowupChart_toricChartStructure hB hToricBaseChange, logChartSaturatedBaseChange_toricChartStructure hB hToricBaseChange⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure
