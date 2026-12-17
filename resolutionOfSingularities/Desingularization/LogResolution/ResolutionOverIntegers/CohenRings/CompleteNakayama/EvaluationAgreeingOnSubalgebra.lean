import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.SubalgebraPrimeAvoidance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.BoundaryTubeMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh]
  [Field kb] [Field Kb] [Algebra kb Kb] {jj r : ℕ} {m : ℕ} {t : Fin m → Λ}

theorem map_mem_affineRing {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)} {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh}
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb} {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}
    (hprod : IsProductDoubleChartOver F FGh ι X D zc) {a : K} (ha : a ∈ zc.A) : ι a ∈ D.R := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, ⟨B₀, hB₀, -, -, hDR⟩, -⟩ := hprod
  rw [hDR]
  refine Algebra.subset_adjoin (Or.inl ?_)
  rw [hB₀]
  exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩)))

theorem exists_mem_eval_eq_of_agree_on_subalgebra (V : PerfectCompleteValuation p O) (hB : ChartAxioms Λ) {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
    {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb}
    {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X} (hprod : IsProductDoubleChartOver F FGh ι X D zc)
    {ξ : WittVector p O} (hd : IsDistinguished V ξ) {Ra Rb : Subalgebra Λ Kh} (ηa : Ra →+* UntiltField V ξ) (ηb : Rb →+* UntiltField V ξ)
    (ka : ∀ x : Ra, ηa x = 0 ↔ ¬ IsUnitIn Ra (x : Kh)) (kb' : ∀ x : Rb, ηb x = 0 ↔ ¬ IsUnitIn Rb (x : Kh))
    (hRa : Ra ∈ spec D.R) (hRb : Rb ∈ spec D.R)
    (hag : ∀ a ∈ zc.A, ∀ (h1 : ι a ∈ Ra) (h2 : ι a ∈ Rb), ηa ⟨ι a, h1⟩ = ηb ⟨ι a, h2⟩)
    (y : K) (h1 : ι y ∈ Ra) : ∃ h2 : ι y ∈ Rb, ηa ⟨ι y, h1⟩ = ηb ⟨ι y, h2⟩ := by
  have : IsDomain (UntiltRing V ξ) := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hd).2.1
  obtain ⟨hle, hfr⟩ := (hB.spec_iff.1 hRa).2
  have hleb : D.R ≤ Rb := (hB.spec_iff.1 hRb).2.1
  obtain ⟨a, ha, b, hb, hbU, hy⟩ := hfr _ h1
  let inc : D.R →+* Ra := (Subalgebra.inclusion hle).toRingHom
  let q : Ideal D.R := RingHom.ker (ηa.comp inc)
  haveI : q.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ z : D.R, z ∈ q ↔ ηa ⟨(z : Kh), hle z.2⟩ = 0 := fun z => Iff.rfl
  have hbq : (⟨b, hb⟩ : D.R) ∉ q := by
    rw [hmem]
    intro h0
    exact ((ka ⟨b, hle hb⟩).1 h0) hbU
  have hcy : ((⟨b, hb⟩ : D.R) : Kh) * ι y ∈ D.R := by
    show b * ι y ∈ D.R
    rw [hy, mul_div_cancel₀ _ hbU.2.1]
    exact ha
  obtain ⟨s, hs, hsR, hsq, hsy⟩ := exists_mem_subalgebra_not_mem_prime_mul_mem F FGh ι X D zc hprod q y _ hbq hcy
  rw [hmem] at hsq
  have hsb : ηb ⟨ι s, hleb hsR⟩ ≠ 0 := by
    rw [← hag s hs]
    exact hsq
  have hUb : IsUnitIn Rb (ι s) := by
    by_contra hn
    exact hsb ((kb' ⟨ι s, hleb hsR⟩).2 hn)
  have hsyR : ι (s * y) ∈ D.R := map_mem_affineRing hprod hsy
  have eιy : ι y = ι (s * y) * (ι s)⁻¹ := by
    rw [map_mul, mul_comm (ι s), mul_assoc, mul_inv_cancel₀ hUb.2.1, mul_one]
  have h2 : ι y ∈ Rb := by
    rw [eιy]
    exact Rb.mul_mem (hleb hsyR) hUb.2.2
  refine ⟨h2, ?_⟩
  have ea : ηa ⟨ι (s * y), hle hsyR⟩ = ηa ⟨ι s, hle hsR⟩ * ηa ⟨ι y, h1⟩ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (map_mul ι s y)
  have eb : ηb ⟨ι (s * y), hleb hsyR⟩ = ηb ⟨ι s, hleb hsR⟩ * ηb ⟨ι y, h2⟩ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (map_mul ι s y)
  have e := hag (s * y) hsy (hle hsyR) (hleb hsyR)
  rw [ea, eb, hag s hs (hle hsR) (hleb hsR)] at e
  exact mul_left_cancel₀ hsb e

theorem support_iff_and_eval_heq_of_agree_on_subalgebra (V : PerfectCompleteValuation p O) (hB : ChartAxioms Λ) {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
    {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb}
    {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X} (hprod : IsProductDoubleChartOver F FGh ι X D zc)
    {P1 P2 : UntiltPoint V Λ Kh t} (hR1 : P1.R ∈ spec D.R) (hR2 : P2.R ∈ spec D.R) (hξ : P1.ξ = P2.ξ)
    (hag : ∀ a ∈ zc.A, ∀ (h1 : ι a ∈ P1.R) (h2 : ι a ∈ P2.R), HEq (P1.η ⟨ι a, h1⟩) (P2.η ⟨ι a, h2⟩)) :
    (∀ y : K, ι y ∈ P1.R ↔ ι y ∈ P2.R) ∧
    (∀ (y : K) (h1 : ι y ∈ P1.R) (h2 : ι y ∈ P2.R), HEq (P1.η ⟨ι y, h1⟩) (P2.η ⟨ι y, h2⟩)) := by
  obtain ⟨ξ1, d1, R1, η1, k1, a1, b1⟩ := P1
  obtain ⟨ξ2, d2, R2, η2, k2, a2, b2⟩ := P2
  simp only at hξ hR1 hR2 hag ⊢
  subst hξ
  have hag' : ∀ a ∈ zc.A, ∀ (h1 : ι a ∈ R1) (h2 : ι a ∈ R2), η1 ⟨ι a, h1⟩ = η2 ⟨ι a, h2⟩ :=
    fun a ha h1 h2 => eq_of_heq (hag a ha h1 h2)
  have f12 := exists_mem_eval_eq_of_agree_on_subalgebra V hB hprod d1 η1 η2 k1 k2 hR1 hR2 hag'
  have f21 := exists_mem_eval_eq_of_agree_on_subalgebra V hB hprod d1 η2 η1 k2 k1 hR2 hR1 (fun a ha h1 h2 => (hag' a ha h2 h1).symm)
  refine ⟨fun y => ⟨fun h => (f12 y h).1, fun h => (f21 y h).1⟩, fun y h1 h2 => heq_of_eq ?_⟩
  exact (f12 y h1).2
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
