import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChartOfToricFPair
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayUnitsMonotone
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ExistsToricPairOfLogCoordinates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A R : Subalgebra Λ K) (πR : Set K),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → ∀ (C : LogCoordinates R πR) (α : Fin C.r → ℤ) (hα : IsInterior C.Q α),
    unitMonomial C.e α ∈ nonUnitsIn R → (p : K) ∈ spanIn R {unitMonomial C.e α} → (∀ i, algebraMap Λ K (t i) ∈ spanIn R {unitMonomial C.e α}) →
    ∃ s ∈ A, IsUnitIn R s ∧ ∃ (hem : ∀ q ∈ C.Q, unitMonomial C.e q ∈ away A s) (c : ℕ) (y : Fin c → K) (hy : ∀ i, y i ∈ away A s),
      (∀ i, ∃ j, y j = C.y i) ∧
      ∃ (S : Type u) (_ : CommRing S) (T0 : ToricFPair p C.Q c S),
        IsAdicComplete (Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hα.1⟩)}) S ∧
        ∃ ψ0 : S →+* away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, hem α hα.1⟩ : away A s)},
          Function.Surjective ψ0 ∧
          RingHom.ker ψ0 ≤ Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hα.1⟩)} ∧
          (∀ q : C.Q, ψ0 (T0.χ (Multiplicative.ofAdd q)) = Ideal.Quotient.mk _ ⟨unitMonomial C.e q, hem q q.2⟩) ∧
          ∀ i, ψ0 (T0.y i) = Ideal.Quotient.mk _ ⟨y i, hy i⟩

theorem existsToricChartOfPrincipal_of_existsToricPair (hCh : ExistsToricPairOfLogCoordinates Λ) : ExistsToricChartOfPrincipal Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ π A R Sg _hpu hA hR hSg hgen hpπ htπ h1 hPr C
  haveI : IsNoetherianRing Λ := hB.noeth
  have hAR : A ≤ R := ((chartAxioms_of_isNoetherianRing Λ).spec_iff.1 hR).2.1
  have hπR : π R = spanIn R Sg := hgen.2 R hR
  have hsub : π R ⊆ R := hπR ▸ EtaleToricBoundary.spanIn_subset (fun x hx => hAR (hgen.1 hx))
  obtain ⟨a₀, ha₀, -, hrad₀⟩ := C.bdry
  have hne : ∃ f ∈ π R, f ≠ 0 := by
    have h0 : unitMonomial C.e a₀ ∈ radicalIn R (π R) := by
      rw [hrad₀]; exact mem_radicalIn_of_mem (Set.singleton_subset_iff.2 (C.mem a₀ ha₀)) rfl
    obtain ⟨-, n, hn⟩ := h0
    have hspan : spanIn R (π R) = π R := by rw [hπR, spanIn_spanIn]
    exact ⟨_, (Set.ext_iff.1 hspan _).1 hn, pow_ne_zero _ (ToricChartExistence.unitMonomial_ne_zero C.e a₀)⟩
  obtain ⟨f, hf, hf0⟩ := hne
  obtain ⟨α, hαint, -, hprinc⟩ := exists_isInterior_radicalIn_eq_unitMonomial C hsub hf hf0
  have hπα : π R = spanIn R {unitMonomial C.e α} := hprinc hPr
  have heR : unitMonomial C.e α ∈ R := C.mem α hαint.1
  have heNonU : unitMonomial C.e α ∈ nonUnitsIn R := by
    refine ⟨heR, fun hU => h1 ?_⟩
    rw [hπα, mem_spanIn_singleton_iff]
    exact ⟨⟨(unitMonomial C.e α)⁻¹, hU.2.2⟩, by
      show (unitMonomial C.e α)⁻¹ * unitMonomial C.e α = 1
      exact inv_mul_cancel₀ (ToricChartExistence.unitMonomial_ne_zero C.e α)⟩
  have hp : (p : K) ∈ spanIn R {unitMonomial C.e α} := hπα ▸ hpπ R hR
  have ht : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {unitMonomial C.e α} := fun i => hπα ▸ htπ R hR i
  obtain ⟨u, huA, huR, -, -, hgpr, hsgen⟩ := exists_isUnitIn_away_of_radicalIn_eq hR hSg hgen.1 heR (IsPrincipalAt π R)
    (by rw [hπR.symm.trans hπα, radicalIn_spanIn_singleton]) (fun _ => hπR.symm.trans hπα)
  have hu0 : u ≠ 0 := huR.2.1
  obtain ⟨hA1, hspec1⟩ := (chartAxioms_of_isNoetherianRing Λ).away_chart hA huA hu0
  have hR1 : R ∈ spec (away A u) := by rw [hspec1]; exact ⟨hR, huR⟩
  have hpA1 : (p : K) ∈ spanIn (away A u) {unitMonomial C.e α} := by
    rw [(chartAxioms_of_isNoetherianRing Λ).span_local]
    intro R' hR'
    have hle : away A u ≤ R' := ((chartAxioms_of_isNoetherianRing Λ).spec_iff.1 hR').2.1
    rw [hspec1] at hR'
    have : (p : K) ∈ spanIn R' Sg := hgen.2 R' hR'.1 ▸ hpπ R' hR'.1
    exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 fun σ hσ => spanIn_mono_subalgebra hle ((hsgen σ hσ).2 hPr)) this
  obtain ⟨g1, hg1⟩ := mem_spanIn_singleton_iff.1 hpA1
  obtain ⟨s, hsA1, hsR, hem, c, y, hy, hyC, S, _, T0, hcc, ψ0, hψs, hψk, hψχ, hψy⟩ :=
    hCh p κ red ee m sb t ph hB K (away A u) R (π R) hA1 hR1 C α hαint heNonU hp ht
  have hs0 : s ≠ 0 := hsR.2.1
  obtain ⟨hA2, -⟩ := (chartAxioms_of_isNoetherianRing Λ).away_chart hA1 hsA1 hs0
  haveI : IsNoetherianRing (away (away A u) s) := ((chartAxioms_of_isNoetherianRing Λ).chart hA2).1
  have hA1A2 : away A u ≤ away (away A u) s := le_away _ _
  obtain ⟨T, hT⟩ := ToricChartExistence.exists_subalgebraToricChart_of_toricFPair p (away (away A u) s) hαint hem y hy ⟨g1, hA1A2 g1.2⟩
    (Subtype.ext (by
      show ((p : ℕ) : K) = unitMonomial C.e α * (g1 : K)
      rw [mul_comm]; exact hg1.symm)) T0 hcc ψ0 hψs hψk hψχ hψy
  obtain ⟨n, hnA, hEq⟩ := exists_away_away_eq huA hsA1 hu0 hs0
  have hs'A : u * (u ^ n * s) ∈ A := A.mul_mem huA hnA
  have hs'R : IsUnitIn R (u * (u ^ n * s)) := isUnitIn_mul huR (isUnitIn_mul ⟨pow_mem huR.1 n, pow_ne_zero _ huR.2.1, by rw [← inv_pow]; exact pow_mem huR.2.2 n⟩ hsR)
  have key : ∀ A'' : Subalgebra Λ K, away (away A u) s = A'' →
      ∃ T' : SubalgebraToricChart p A'' C.Q C.e α, ∀ i, ∃ j, T'.y j = C.y i := by
    intro A'' h
    subst h
    refine ⟨T, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hyC i
    obtain ⟨k, hk⟩ := hT j
    exact ⟨k, hk.trans hj⟩
  refine ⟨_, hs'A, hs'R, α, key _ hEq, fun R' hR' => ?_⟩
  have hR'A : R' ∈ spec A ∧ IsUnitIn R' (u * (u ^ n * s)) := by
    have := ((chartAxioms_of_isNoetherianRing Λ).away_chart hA hs'A hs'R.2.1).2
    rw [this] at hR'
    exact hR'
  have hle : away A u ≤ R' := (hEq ▸ hA1A2).trans ((chartAxioms_of_isNoetherianRing Λ).spec_iff.1 hR').2.1
  rw [hgen.2 R' hR'A.1]
  apply Set.Subset.antisymm
  · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 fun σ hσ => spanIn_mono_subalgebra hle ((hsgen σ hσ).2 hPr))
  · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (by
      rintro _ rfl; exact spanIn_mono_subalgebra hle (hgpr hPr)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
