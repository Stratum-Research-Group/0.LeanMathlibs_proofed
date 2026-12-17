import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.PrincipalOpensBasisOfFiniteGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {n : ℕ}

theorem le_of_mem_spec {A R : Subalgebra k L} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isNormalAffineChart_adjoinInverse_and_spec_eq (G : TorusGrading k L n) {A : Subalgebra k L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (g : A) (hg : (g : L) ≠ 0) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (adjoinInverse A (g : L)) ∧ spec (adjoinInverse A (g : L)) = {R | R ∈ spec A ∧ IsUnitIn R (g : L)} :=
  ⟨(Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.localizationAwayIsChart k L n G A g hA g.2 hg).1, (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.localizationAwayIsChart k L n G A g hA g.2 hg).2.1⟩

theorem exists_spec_adjoinInverse_subset_of_one_not_mem_spanIn (G : TorusGrading k L n) {A : Subalgebra k L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (π : A) {R : Subalgebra k L}
    {O' : PointSpace k L} (hO : IsOpenSubspace O' (spec A)) (hR : R ∈ O') (h1 : (1 : L) ∉ spanIn R {(π : L)}) :
    ∃ g : A, (g : L) ≠ 0 ∧ g ∉ Ideal.span {π} ∧ ∀ g₀ : A, (g₀ : L) ≠ 0 → R ∈ spec (adjoinInverse A (g₀ : L)) →
      R ∈ spec (adjoinInverse (adjoinInverse A (g₀ : L)) (g : L)) ∧ spec (adjoinInverse (adjoinInverse A (g₀ : L)) (g : L)) ⊆ O' := by
  obtain ⟨g, hgA, hg0, hgi, hsub⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.principalOpensFormBasis k L A O' R hA hO hR
  have hAR : A ≤ R := le_of_mem_spec (hO.1 hR)
  refine ⟨⟨g, hgA⟩, hg0, fun hm => h1 ?_, fun g₀ hg₀ hR₀ => ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
    have hc' : (c : L) * π = g := congrArg Subtype.val hc
    refine Submodule.mem_span_singleton.2 ⟨⟨g⁻¹ * c, mul_mem hgi (hAR c.2)⟩, ?_⟩
    show g⁻¹ * c * π = 1
    rw [mul_assoc, hc', inv_mul_cancel₀ hg0]
  · have e := adjoinInverse_adjoinInverse A g₀.2 hgA hg₀ hg0
    have s1 := (isNormalAffineChart_adjoinInverse_and_spec_eq G hA (g₀ * ⟨g, hgA⟩) (mul_ne_zero hg₀ hg0)).2
    have s2 := (isNormalAffineChart_adjoinInverse_and_spec_eq G hA ⟨g, hgA⟩ hg0).2
    rw [(isNormalAffineChart_adjoinInverse_and_spec_eq G hA g₀ hg₀).2] at hR₀
    have e' : spec (adjoinInverse (adjoinInverse A (g₀ : L)) g) = {R | R ∈ spec A ∧ IsUnitIn R ((g₀ : L) * g)} := by
      rw [e]; exact s1
    rw [show ((⟨g, hgA⟩ : A) : L) = g from rfl, e']
    refine ⟨⟨hR₀.1, mul_mem hR₀.2.1 (hAR hgA), mul_ne_zero hg₀ hg0, ?_⟩, fun R' hR' => hsub ?_⟩
    · rw [mul_inv]; exact mul_mem hR₀.2.2.2 hgi
    · have : R' ∈ spec (adjoinInverse A g) := by
        rw [show adjoinInverse A g = adjoinInverse A ((⟨g, hgA⟩ : A) : L) from rfl, s2]
        refine ⟨hR'.1, le_of_mem_spec hR'.1 hgA, hg0, ?_⟩
        show g⁻¹ ∈ R'
        rw [show g⁻¹ = (g₀ : L) * ((g₀ : L) * g)⁻¹ by field_simp]
        exact mul_mem (le_of_mem_spec hR'.1 g₀.2) hR'.2.2.2
      exact this
end

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb]
  {m : ℕ} (t : Fin m → Λ) (V : PerfectCompleteValuation p O)
variable {r : ℕ} (AA : Subalgebra Λ K) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
  (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})

theorem isReductionCompatible_of_isDoubleChartOfTilt {red : Λ →+* κ}
    (hred : ∀ c : Λ, eκ (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap κ AAb (red c)))
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} (hT : IsDoubleChartOfTilt AA AAb α X Xb eκ D) : IsReductionCompatible V red D := fun c =>
  hT.2.2.2.2.1 _ _ _ _ (hred c) rfl rfl

theorem exists_tiltPairWithChartBasis {jj : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety κ Kb jj) (ch : Set (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb))
    (red : Λ →+* κ) (honto : Function.Surjective red)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA) (hX : F.X = spec AA) (hAb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AAb) (hXb : Fb.X = spec AAb)
    (hs : ∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) (hsb : ∀ R ∈ Fb.X, IsStrictNormalCrossingsPrincipal (pullback Fb.X Fb.π) R)
    (hπ : ∀ R ∈ F.X, pullback F.X F.π R = spanIn R {∏ i, ((X i : AA) : K) ^ α i})
    (hπb : ∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {∏ i, ((Xb i : AAb) : Kb) ^ α i})
    (hred : ∀ c : Λ, eκ (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap κ AAb (red c)))
    (hTie : ∀ D ∈ ch, IsDoubleChartOfTilt AA AAb α X Xb eκ D) (hLoc : IsClosedUnderLocalization V t ch AA AAb α X Xb eκ)
    (cov : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∃ D ∈ ch, R ∈ spec D.R)
    (covb : ∀ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R → ∃ D ∈ ch, R ∈ spec D.Rb) :
    ∃ T : TiltPairWithChartBasis V Λ K κ Kb t jj, T.F = F ∧ T.Fb = Fb ∧ T.ch = ch ∧ T.red = red := by
  refine ⟨{ F := F, Fb := Fb, ch := ch, snc := fun R h => (hs R h).1, sncb := fun R h => (hsb R h).1
            chR := fun D hD => ?_, chRb := fun D hD => ?_, cov := cov, covb := covb
            indep := fun D hD D' hD' => corresponds_of_isDoubleChartOfTilt AA AAb α X Xb eκ (hTie D hD) (hTie D' hD')
            red := red, red_onto := honto, compat := fun D hD => isReductionCompatible_of_isDoubleChartOfTilt V AA AAb α X Xb eκ hred (hTie D hD)
            basis := fun R hR h1 O' hO hRO => ?_, basisb := fun R hR h1 O' hO hRO => ?_ }, rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨g, b, hg, -, hR, -, -⟩, -, hp', -⟩ := hTie D hD
    have hc := isNormalAffineChart_adjoinInverse_and_spec_eq F.G hA g hg
    have hsub : spec D.R ⊆ F.X := by rw [hR, hc.2, hX]; exact fun _ h => h.1
    exact ⟨hR ▸ hc.1, hsub, fun R h => by rw [hπ R (hsub h), hp']⟩
  · obtain ⟨⟨g, b, -, hb, -, hR, -⟩, -, -, hp', -⟩ := hTie D hD
    have hc := isNormalAffineChart_adjoinInverse_and_spec_eq Fb.G hAb b hb
    have hsub : spec D.Rb ⊆ Fb.X := by rw [hR, hc.2, hXb]; exact fun _ h => h.1
    exact ⟨hR ▸ hc.1, hsub, fun R h => by rw [hπb R (hsub h), hp']⟩
  · obtain ⟨D, hD, hRD⟩ := cov R hR h1
    obtain ⟨⟨g₀, b₀, hg₀, -, hDR, -, -⟩, -⟩ := hTie D hD
    obtain ⟨g, hg, hn, H⟩ := exists_spec_adjoinInverse_subset_of_one_not_mem_spanIn F.G hA (∏ i, X i ^ α i) (hX ▸ hO) hRO (by
      rw [hπ R hR] at h1; simpa using h1)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (eκ (Ideal.Quotient.mk _ g))
    have hb0 : (b : Kb) ≠ 0 := fun h0 => hn (by
      rw [show b = 0 from Subtype.ext h0, map_zero, eq_comm, map_eq_zero_iff _ eκ.injective] at hb
      exact Ideal.Quotient.eq_zero_iff_mem.1 hb)
    obtain ⟨D'', hD'', e, -⟩ := hLoc D hD g b hg hb0 hb.symm
    rw [hDR] at e hRD
    exact ⟨D'', hD'', e ▸ (H g₀ hg₀ hRD).1, e ▸ (H g₀ hg₀ hRD).2⟩
  · obtain ⟨D, hD, hRD⟩ := covb R hR h1
    obtain ⟨⟨g₀, b₀, -, hb₀, -, hDR, -⟩, -⟩ := hTie D hD
    obtain ⟨b, hb, hn, H⟩ := exists_spec_adjoinInverse_subset_of_one_not_mem_spanIn Fb.G hAb (∏ i, Xb i ^ α i) (hXb ▸ hO) hRO (by
      rw [hπb R hR] at h1; simpa using h1)
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (eκ.symm (Ideal.Quotient.mk _ b))
    have hgb : eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ b := by rw [hg, RingEquiv.apply_symm_apply]
    have hg0 : (g : K) ≠ 0 := fun h0 => hn (by
      rw [show g = 0 from Subtype.ext h0, map_zero, map_zero] at hgb
      exact Ideal.Quotient.eq_zero_iff_mem.1 hgb.symm)
    obtain ⟨D'', hD'', -, e, -⟩ := hLoc D hD g b hg0 hb hgb
    rw [hDR] at e hRD
    exact ⟨D'', hD'', e ▸ (H b₀ hb₀ hRD).1, e ▸ (H b₀ hb₀ hRD).2⟩

theorem isClosedUnderLocalization_setOf_isDoubleChartOfTilt (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb → Prop)
    (hQ : ∀ (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (θ : D.S →+* D'.S) (h : D.S) (g : D.R) (gb : D.Rb),
      (g : K) ≠ 0 → IsDoubleChartLocalization D D' θ h g gb → Q D → Q D') :
    IsClosedUnderLocalization V t {D | IsDoubleChartOfTilt AA AAb α X Xb eκ D ∧ Q D} AA AAb α X Xb eκ := by
  intro D hD a b ha hb hab
  obtain ⟨D', θ, h, g, gb, e1, e2, L, hT⟩ := exists_isDoubleChartLocalization_of_isDoubleChartOfTilt AA AAb α X Xb eκ hD.1 a b ha hb hab
  exact ⟨D', ⟨hT, hQ D D' θ h g gb (e1 ▸ ha) L hD.2⟩, e1 ▸ L.hR, e2 ▸ L.hRb, L.corresponds V⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
