import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogChartFaceIsUnitFace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
universe u

section
variable {K : Type u} [Field K]

theorem unitMonomial_add {n : ℕ} (e : Fin n → Kˣ) (a b : Fin n → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  simp [zpow_add]

theorem unitMonomial_zero {n : ℕ} (e : Fin n → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_ne_zero {n : ℕ} (e : Fin n → Kˣ) (a : Fin n → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _

theorem unitMonomial_neg {n : ℕ} (e : Fin n → Kˣ) (a : Fin n → ℤ) : unitMonomial e (-a) = (unitMonomial e a)⁻¹ := by
  have h := unitMonomial_add e a (-a)
  rw [add_neg_cancel, unitMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem unitMonomial_nsmul {n : ℕ} (e : Fin n → Kˣ) (m : ℕ) (a : Fin n → ℤ) : unitMonomial e (m • a) = unitMonomial e a ^ m := by
  induction m with
  | zero => simp [unitMonomial_zero]
  | succ m ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_zsmul {n : ℕ} (e : Fin n → Kˣ) (m : ℤ) (a : Fin n → ℤ) : unitMonomial e (m • a) = unitMonomial e a ^ m := by
  rcases Int.eq_nat_or_neg m with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul, unitMonomial_nsmul, zpow_natCast]
  · rw [neg_smul, unitMonomial_neg, natCast_zsmul, unitMonomial_nsmul, zpow_neg, zpow_natCast]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isIntegral_of_le {B C : Subalgebra k K} (h : B ≤ C) {x : K} (hx : IsIntegral B x) : IsIntegral C x := by
  obtain ⟨P, hP, hPx⟩ := hx
  refine ⟨P.map (Subalgebra.inclusion h).toRingHom, hP.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hPx

theorem adjoin_unitMonomial_eq_normalization (A : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q' Q'' : AddSubmonoid (Fin r → ℤ))
    (hN : ∀ x : K, IsIntegral (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})) x →
      x ∈ Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})) (hle : Q'' ≤ Q')
    (hsat : ∀ q ∈ Q', ∃ m : ℕ, 0 < m ∧ m • q ∈ Q'') :
    Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) =
      normalization (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q'', f = unitMonomial e q})) := by
  set B := Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q'', f = unitMonomial e q}) with hB
  have hBA : B ≤ Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) := by
    apply Algebra.adjoin_le
    rintro _ (ha | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ha)
    · exact Algebra.subset_adjoin (Or.inr ⟨q, hle hq, rfl⟩)
  have hint : ∀ x ∈ B, IsIntegral B x := fun x hx => by
    have : IsIntegral B (algebraMap B K ⟨x, hx⟩) := isIntegral_algebraMap
    simpa using this
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (ha | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (hint x (Algebra.subset_adjoin (Or.inl ha)))
    · obtain ⟨m, hm, hmq⟩ := hsat q hq
      apply Algebra.subset_adjoin
      show IsIntegral B (unitMonomial e q)
      refine IsIntegral.of_pow hm ?_
      rw [← unitMonomial_nsmul]
      exact hint _ (Algebra.subset_adjoin (Or.inr ⟨_, hmq, rfl⟩))
  · apply Algebra.adjoin_le
    intro x hx
    exact hN x (isIntegral_of_le hBA hx)

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h1 : Dominates R₁ R₂) (h2 : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_mem_spec_dominates_of_le [FaithfulSMul k K] {A A' R' : Subalgebra k K} (h : A ≤ A') (hR' : R' ∈ spec A') :
    ∃ R ∈ spec A, Dominates R' R := by
  obtain ⟨P, hP, rfl⟩ := hR'
  obtain ⟨R, ⟨hR, hd⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP)
    (h.trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec ⟨P, hP, rfl⟩))
  exact ⟨R, hR, hd⟩

theorem spanIn_eq_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S T : Set K} (hST : spanIn R S = spanIn R T) :
    spanIn R' S = spanIn R' T := by
  have key : ∀ S T : Set K, spanIn R S ⊆ spanIn R T → spanIn R' S ⊆ spanIn R' T := by
    intro S T hle
    show (Submodule.span R' S : Set K) ⊆ Submodule.span R' T
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span R T := hle (Submodule.subset_span hx)
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha =>
        have hc : c • a = (⟨(c : K), h c.2⟩ : R') • a := rfl
        rw [hc]
        exact Submodule.smul_mem _ _ ha
  exact Set.Subset.antisymm (key S T hST.le) (key T S hST.ge)

theorem eq_of_dominates_of_mem_space [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) {S : Subalgebra k K} (hS : IsLocalSubalgebra S)
    {R₁ R₂ : Subalgebra k K} (h1 : R₁ ∈ F.X) (h2 : R₂ ∈ F.X) (d1 : Dominates S R₁) (d2 : Dominates S R₂) :
    R₁ = R₂ := by
  have : IsLocalRing S := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff).1 hS
  exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.eq_of_isSeparatedSpace_of_dominates (U := F.X) F.var.2 S h1 h2 d1 d2

theorem pullback_eq_spanIn_of_dominates [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) {A R R' : Subalgebra k K}
    (hOver : LiesOver (spec A) F.X) (hR : R ∈ spec A) (hR' : IsLocalSubalgebra R') (hd : Dominates R' R) {S : Set K}
    (hpull : pullback F.X F.π R = spanIn R S) : pullback F.X F.π R' = spanIn R' S := by
  obtain ⟨x₀, hx₀, hdx⟩ := hOver R hR
  have hRloc : IsLocalSubalgebra R := by obtain ⟨P, hP, rfl⟩ := hR; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP
  have e : ∀ T : Subalgebra k K, IsLocalSubalgebra T → Dominates T R →
      {f | ∃ x ∈ F.X, Dominates T x ∧ f ∈ F.π x} = F.π x₀ := by
    intro T hT hTR
    ext f
    constructor
    · rintro ⟨x, hx, hTx, hf⟩
      have := eq_of_dominates_of_mem_space F hT hx hx₀ hTx (dominates_trans hTR hdx)
      subst this
      exact hf
    · intro hf
      exact ⟨x₀, hx₀, dominates_trans hTR hdx, hf⟩
  unfold pullback at hpull ⊢
  rw [e R' hR' hd]
  rw [e R hRloc ⟨le_rfl, Set.Subset.rfl⟩] at hpull
  exact spanIn_eq_of_le hd.1 hpull
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
