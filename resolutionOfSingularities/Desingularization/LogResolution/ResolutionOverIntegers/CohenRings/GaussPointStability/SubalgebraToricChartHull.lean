import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
universe u
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}
variable {K : Type u} [Field K] [Algebra k K]

theorem monomialHullGenerators_of_subalgebraToricChart [FaithfulSMul k K] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hMo : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hFa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartFaceIdealIsPrime k)
    (hPer : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists k t) (hN : NormalizedBlowupProperties k) {X : PointSpace k K} {π₀ : IdealSheaf k K} {V : PointSpace k K}
    (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) (hpX : ∀ R ∈ X, (p : K) ∈ π₀ R)
    (htX : ∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) (hG : IsGoodOverBase X π₀ V)
    {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} {A1 A R : Subalgebra k K}
    (T1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A1 Q e α) (hprin : ∀ R' ∈ spec A1, pullback X π₀ R' = spanIn R' {unitMonomial e α})
    (hA1A : A1 ≤ A) (hAA1 : spec A ⊆ spec A1) (hAV : spec A ⊆ V) (hRA : R ∈ spec A)
    (hface0 : ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → q = 0)
    {Sg : Finset (Fin r → ℤ)} (hSg : AddSubmonoid.closure (Sg : Set (Fin r → ℤ)) = Q)
    (hstrat : ∀ U ⊆ Sg, ∀ b ∈ A, b ∈ spanIn R (unitMonomial e '' (U : Set (Fin r → ℤ))) →
      b ∈ spanIn A (unitMonomial e '' (U : Set (Fin r → ℤ))))
    {Jb : IdealSheaf k K} {SI : Set K} (hJ : ∀ R' ∈ spec A, Jb R' = spanIn R' SI) (hSIA : SI ⊆ A)
    {T : Set K} (hT : ∀ t' ∈ T, ∃ q ∈ Q, ∃ u, u ≠ 0 ∧ u ∈ A ∧ u⁻¹ ∈ A ∧ t' = u * unitMonomial e q)
    (hTmin : ∀ t' ∈ T, ∃ f ∈ SI, ∃ Tf : Set K, t' ∈ Tf ∧ Tf.Finite ∧ Tf ⊆ boundaryMonoid (pullback X π₀) R ∧ f ∈ spanIn R Tf ∧
      ∀ M ⊆ boundaryMonoid (pullback X π₀) R, f ∈ spanIn R M → Tf ⊆ spanIn R M)
    (hJT : SI ⊆ spanIn A T) :
    ∀ R'' ∈ spec A, T ⊆ boundaryMonoid (pullback X π₀) R'' ∧ Jb R'' ⊆ spanIn R'' T ∧
      ∀ M ⊆ boundaryMonoid (pullback X π₀) R'', Jb R'' ⊆ spanIn R'' M → T ⊆ spanIn R'' M := by
  intro R'' hR''
  have hAR'' := le_of_mem_spec hR''
  have hAR := le_of_mem_spec hRA
  have heα : ∀ R' ∈ spec A, unitMonomial e α ∈ R' := fun R' h => le_of_mem_spec h (hA1A (T1.emem _ T1.αint.1))
  refine ⟨fun t' ht => ?_, ?_, fun M hM hJM t' ht => ?_⟩
  · obtain ⟨q, hq, u, hu0, huA, huiA, rfl⟩ := hT t' ht
    have heq : unitMonomial e q ∈ R'' := hAR'' (hA1A (T1.emem _ hq))
    refine ⟨R''.mul_mem (hAR'' huA) heq, mul_ne_zero hu0 (ToricChart.ConvexFaceDuality.unitMonomial_ne_zero e q), fun x hx => ?_⟩
    rw [hprin R'' (hAA1 hR'')] at hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
    have hcx : x = (c : K) * unitMonomial e α := by rw [← hc]; rfl
    obtain ⟨n, hn⟩ := T1.αint.2 q hq
    have h1 : unitMonomial e α ^ n = unitMonomial e (n • α - q) * unitMonomial e q := by
      rw [← unitMonomial_nsmul, ← ToricChart.ConvexFaceDuality.unitMonomial_add, sub_add_cancel]
    refine ⟨by rw [hcx]; exact R''.mul_mem c.2 (heα R'' hR''), n, ?_⟩
    have h2 : x ^ n = ((c : K) ^ n * unitMonomial e (n • α - q) * u⁻¹) * (u * unitMonomial e q) := by
      rw [hcx, mul_pow, h1]; field_simp
    rw [h2]
    exact mul_mem_spanIn (R''.mul_mem (R''.mul_mem (R''.pow_mem c.2 n) (hAR'' (hA1A (T1.emem _ hn))))
      (hAR'' huiA)) (mem_spanIn_of_mem rfl)
  · rw [hJ R'' hR'']
    exact spanIn_subset_of_subset fun f hf => spanIn_subset_spanIn_of_le hAR'' (hJT hf)
  · obtain ⟨f, hfSI, Tf, htTf, hTff, hTfM, hfTf, hTfmin⟩ := hTmin t' ht
    obtain ⟨ξ, hξA, hRξ, hR''ξ, hUξ⟩ := exists_mem_spec_le_and_isUnitIn_monomial_of hB hFa hW0 hpu T1 hA1A hAA1 hRA hface0 hSg hstrat hR''
    have hMξ : M ⊆ boundaryMonoid (pullback X π₀) ξ := by
      intro m hm
      obtain ⟨⟨n, c, hc, hcm⟩, -⟩ := exists_pow_eq_mul_and_eq_unit_mul_monomial hMo hW0 hpu T1 (hAA1 hR'') (hprin R'' (hAA1 hR'')) (hM hm)
      refine ⟨hR''ξ (hM hm).1, (hM hm).2.1, fun x hx => ?_⟩
      rw [hprin ξ (hAA1 hξA)] at hx
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx
      have hdx : x = (d : K) * unitMonomial e α := by rw [← hd]; rfl
      refine ⟨by rw [hdx]; exact ξ.mul_mem d.2 (heα ξ hξA), n, ?_⟩
      have h2 : x ^ n = ((d : K) ^ n * c) * m := by rw [hdx, mul_pow, hcm, mul_assoc]
      rw [h2]
      exact mul_mem_spanIn (ξ.mul_mem (ξ.pow_mem d.2 n) (hR''ξ hc)) (mem_spanIn_of_mem rfl)
    have hfξ : f ∈ spanIn ξ M := spanIn_subset_spanIn_of_le hR''ξ (hJM (by rw [hJ R'' hR'']; exact mem_spanIn_of_mem hfSI))
    have hV : IsNormalVariety V := hG.2.2.1
    have hξV : ξ ∈ normalizedBlowup V (unitIdeal : IdealSheaf k K) := by
      rw [ToricResolution.SimplicialReduction.normalizedBlowup_unitIdeal hN hB hV]; exact hAV hξA
    have hTfξ := hPer K X π₀ V unitIdeal p Fact.out hpu hpX htX hG (ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal V)
      (fun R₀ _ => ToricResolution.SimplicialReduction.isMonomialIdealAt_unitIdeal hG.1 hG.2.1 R₀) R (hAV hRA)
      (Or.inl ⟨_, hprin R (hAA1 hRA)⟩) f (hAR (hSIA hfSI)) Tf hTff hTfM hfTf
      hTfmin ξ hξV hRξ M hMξ hfξ
    have htξ := hTfξ htTf
    obtain ⟨q, hq, u, hu0, huA, huiA, rfl⟩ := hT t' ht
    have heξ : unitMonomial e q ∈ spanIn ξ M := by
      have h3 := mul_mem_spanIn (hR''ξ (hAR'' huiA)) htξ
      rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at h3
    exact mul_mem_spanIn (hAR'' huA)
      (monomial_mem_span_of_mem_span_of_le hMo hW0 hpu T1 hprin (hAA1 hR'') (hAA1 hξA) hR''ξ hUξ hM hq heξ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
