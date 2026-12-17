import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianElementOfChartPair
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianIdeal
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnit_of_mul_left {R : Subalgebra k K} {x y : K} (h : IsUnitIn R (x * y)) (hx : x ∈ R) (hy : y ∈ R) : IsUnitIn R x := by
  refine ⟨hx, left_ne_zero_of_mul h.2.1, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (right_ne_zero_of_mul h.2.1), mul_one]
  rw [e]; exact mul_mem hy h.2.2

theorem spanIn_one_eq_spanIn_of_one_mem {R : Subalgebra k K} {g : K} (hg : g ∈ R) (h1 : (1 : K) ∈ spanIn R {g}) :
    spanIn R {(1 : K)} = spanIn R {g} := by
  show ((Submodule.span R {(1 : K)} : Submodule R K) : Set K) = (Submodule.span R {g} : Set K)
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_span_singleton.2 ⟨⟨g, hg⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
end

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def IsJacobianNeighborhoodGenerator (V W : PointSpace Λ K) (R : Subalgebra Λ K) (g : K) : Prop :=
  ∃ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) (D : c'.S),
    R ∈ spec c'.A ∧ c.A ≤ c'.A ∧
    (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) ∧ IsJacobianElement Vp c c' h L D ∧
    g ∈ c'.A ∧ ∃ b ∈ c'.A, IsUnitIn R b ∧ g ∈ boundaryMonoid (frameBoundaryIdeal F) R ∧
      ∀ R'' ∈ spec c'.A, IsUnitIn R'' b → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, IsCenter P R'' →
        ∀ (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
        IsChartLift c' (AlgHom.id Λ K) P j' τ' → (untiltNorm Vp (j' (c'.C.definingEquation p)) (j' D) : ℝ) = P.seminorm g

set_option maxHeartbeats 1600000 in
theorem exists_chart_generating_jacobianIdeal (hM : ModelProperties Λ) (hPt : ValuativePointProperties Λ) (hVT : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ) (hAC : MonicPolynomialsHaveRoots Vp) (hBig : TubeCoveredByUntiltPoints Vp t F)
    (hInd : JacobianNormIndependentOfCharts Vp t F) {V W : PointSpace Λ K} (hV : IsSncInvariantOpen F V) (hW : IsSncInvariantOpen F W) (hWV : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V)
    (gen : Subalgebra Λ K → K)
    (hgen : ∀ R'' ∈ W, (1 : K) ∉ frameBoundaryIdeal F R'' → IsJacobianNeighborhoodGenerator Vp t F V W R'' (gen R''))
    (hgen1 : ∀ R'' ∈ W, (1 : K) ∈ frameBoundaryIdeal F R'' → gen R'' = 1)
    {R : Subalgebra Λ K} (hR : R ∈ W) (h1 : (1 : K) ∉ frameBoundaryIdeal F R) :
    ∃ (A : Subalgebra Λ K) (S : Set K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn A (fun R'' => spanIn R'' {gen R''}) S ∧ ∃ f ∈ S, f ≠ 0 := by
  obtain ⟨c, c', h, L, D, hRc', hA, hσ, hD, hgA, b, hbA, hbU, hmono, hnb⟩ := hgen R hR h1
  set g : K := gen R with hgdef
  set mm : K := ((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) with hm
  have hmR : mm ∈ frameBoundaryIdeal F R := by
    have e := c'.pi R hRc'
    have : mm ∈ spanIn R {mm} := Submodule.subset_span rfl
    rw [← e] at this; exact this
  obtain ⟨-, n, hn⟩ := hmono.2.2 hmR
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show mm ^ n ∈ Submodule.span R {g} from hn)
  obtain ⟨P, hP, hRP⟩ := id hRc'
  have hrR : (r : K) ∈ localizationAt c'.A P := hRP ▸ r.2
  obtain ⟨a, b₂, hb₂, hab⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff hP).1 hrR
  have hb₂U : IsUnitIn R (b₂ : K) := hRP ▸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.isUnitIn_localizationAt hb₂
  have hfA : b * (b₂ : K) ∈ c'.A := mul_mem hbA b₂.2
  have hf0 : b * (b₂ : K) ≠ 0 := mul_ne_zero hbU.2.1 hb₂U.2.1
  obtain ⟨hchart, hspec⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away c'.chart hfA hf0
  have hrg : (r : K) * g = mm ^ n := by rw [← hr, Subalgebra.smul_def, smul_eq_mul]
  refine ⟨away c'.A (b * (b₂ : K)), {g}, hchart, ?_, ⟨?_, ?_⟩, g, rfl, hmono.2.1⟩
  · rw [hspec]; exact ⟨hRc', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianMonomialNeighborhood.isUnitAt_mul hbU hb₂U⟩
  · rintro x rfl; exact Algebra.subset_adjoin (Or.inl hgA)
  · intro R'' hR''
    rw [hspec] at hR''
    obtain ⟨hR''c, hfU⟩ := hR''
    have hbR : b ∈ R'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR''c hbA
    have hb₂R : (b₂ : K) ∈ R'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR''c b₂.2
    have hbU'' : IsUnitIn R'' b := isUnit_of_mul_left hfU hbR hb₂R
    have hb₂U'' : IsUnitIn R'' (b₂ : K) := isUnit_of_mul_left (by rw [mul_comm]; exact hfU) hb₂R hbR
    have hR''W : R'' ∈ W := c'.sub hR''c
    have hgR'' : g ∈ R'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR''c hgA
    by_cases h1'' : (1 : K) ∈ frameBoundaryIdeal F R''
    · show spanIn R'' {gen R''} = spanIn R'' {g}
      rw [hgen1 R'' hR''W h1'']
      apply spanIn_one_eq_spanIn_of_one_mem hgR''
      have hpi : frameBoundaryIdeal F R'' = spanIn R'' {mm} := c'.pi R'' hR''c
      rw [hpi] at h1''
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R'' {mm} from h1'')
      have hs' : (s : K) * mm = 1 := by rw [← hs, Subalgebra.smul_def, smul_eq_mul]
      have haR : (a : K) ∈ R'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR''c a.2
      have hq : (s : K) ^ n * ((a : K) / b₂) ∈ R'' :=
        mul_mem (pow_mem s.2 n) (by rw [div_eq_mul_inv]; exact mul_mem haR hb₂U''.2.2)
      refine Submodule.mem_span_singleton.2 ⟨⟨_, hq⟩, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul]
      change (s : K) ^ n * ((a : K) / b₂) * g = 1
      rw [← hab, mul_assoc, hrg, ← mul_pow, hs', one_pow]
    · obtain ⟨c₂, c₂', h₂, L₂, D₂, hR₂, hA₂, hσ₂, hD₂, hg₂A, b'', -, hb''U, -, hnb₂⟩ := hgen R'' hR''W h1''
      show spanIn R'' {gen R''} = spanIn R'' {g}
      refine spanIn_singleton_eq_of_seminorm_eq Vp F hM hPt hVT hBig hW hR''W h1''
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR₂ hg₂A) hgR'' hmono.2.1 ?_
      intro P hP hcP
      obtain ⟨j₂, τ₂, hl₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.ChartLiftsOfBoundaryPoints.exists_isChartLift_of_mem_boundaryPoints Vp F Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hAC hM hW P hP R''
        hR''W hcP c₂' hR₂
      obtain ⟨j₁, τ₁, hl₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.ChartLiftsOfBoundaryPoints.exists_isChartLift_of_mem_boundaryPoints Vp F Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hAC hM hW P hP R''
        hR''W hcP c' hR''c
      have e₂ := hnb₂ R'' hR₂ hb''U P hP hcP j₂ τ₂ hl₂
      have e₁ := hnb R'' hR''c hbU'' P hP hcP j₁ τ₁ hl₁
      rw [← e₂, ← e₁]
      exact hInd hAC V W hV hW hWV P hP c₂ c₂' h₂ L₂ D₂ j₂ τ₂ c c' h L D j₁ τ₁ hA₂ hσ₂ hD₂ hl₂ hA hσ hD hl₁
end
end JacobianIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
