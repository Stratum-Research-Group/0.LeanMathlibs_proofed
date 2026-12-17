import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealGenerators end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators.algebraMap_mem_piece_snoc_zero {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''}
    (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) {a : Fin l → ℤ} {f : K'}
    (hf : f ∈ X'.F.G.pc a) : algebraMap K' K'' f ∈ X''.F.G.pc (Fin.snoc a 0) := by
  obtain ⟨h, rfl⟩ := GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X' hf
  have hp := GradedPieceMonomials.prod_zpow_mem_piece X''.F.G X''.v X''.degv (Fin.snoc a 0)
  rw [Fin.prod_univ_castSucc] at hp
  simp only [hv, Fin.snoc_castSucc, Fin.snoc_last, zpow_zero, mul_one] at hp
  have := X''.F.G.mul _ _ _ _ (X''.deg0 h) hp
  rw [zero_add] at this
  rw [map_mul, map_prod, ← IsScalarTower.algebraMap_apply K K' K'' h]
  simpa only [map_zpow₀] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators.isUnitIn_div_of_spanIn_eq {R : Subalgebra k K''} {a b : K''} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : spanIn R {a} = spanIn R {b}) : IsUnitIn R (a / b) := by
  have ha' : a ∈ spanIn R {b} := by rw [← h]; exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul a).symm⟩
  have hb' : b ∈ spanIn R {a} := by rw [h]; exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul b).symm⟩
  obtain ⟨c, hc, hac⟩ := mem_spanIn_singleton_iff.1 ha'
  obtain ⟨c', hc', hbc⟩ := mem_spanIn_singleton_iff.1 hb'
  refine ⟨?_, div_ne_zero ha hb, ?_⟩
  · rw [hac, mul_div_assoc, div_self hb, mul_one]; exact hc
  · rw [inv_div, hbc, mul_div_assoc, div_self ha, mul_one]; exact hc'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators.pullToExtension_eq_spanIn_image_isHomogeneous {j : ℕ} {X : PointSpace k K'} {G' : TorusGrading k K' j} (hX : G'.IsCoveredByHomogeneousCharts X) {J : IdealSheaf k K'}
    (hJ : G'.IsHomogeneousIdeal X J) (R : Subalgebra k K'') :
    pullToExtension X J R = spanIn R ((algebraMap K' K'') ''
      {f | (∃ R' ∈ X, Dominates (comapBase R) R' ∧ f ∈ J R') ∧ IsHomogeneous G' f}) := by
  apply le_antisymm
  · intro x hx
    refine (Submodule.span_le.mpr ?_ : Submodule.span R ((algebraMap K' K'') ''
      {f | ∃ R' ∈ X, Dominates (comapBase R) R' ∧ f ∈ J R'}) ≤ Submodule.span R ((algebraMap K' K'') ''
      {f | (∃ R' ∈ X, Dominates (comapBase R) R' ∧ f ∈ J R') ∧ IsHomogeneous G' f})) hx
    rintro _ ⟨f, ⟨R', hR', hd, hf⟩, rfl⟩
    obtain ⟨A, hA, hAinv, hRA, hAX⟩ := hX R' hR'
    obtain ⟨S, -, hShom, hS⟩ := hJ A hA hAinv hAX
    have hSJ : S ⊆ J R' := by rw [hS R' hRA]; exact Submodule.subset_span
    rw [hS R' hRA] at hf
    change f ∈ Submodule.span R' S at hf
    induction hf using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, ⟨⟨R', hR', hd, hSJ hy⟩, hShom y hy⟩, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul c y _ a =>
      have hc : algebraMap K' K'' (c : K') ∈ R := hd.1 c.2
      change algebraMap K' K'' ((c : K') * y) ∈ Submodule.span R _
      rw [map_mul]; exact Submodule.smul_mem _ (⟨_, hc⟩ : R) a
  · intro x hx
    refine (Submodule.span_mono ?_ : Submodule.span R ((algebraMap K' K'') ''
      {f | (∃ R' ∈ X, Dominates (comapBase R) R' ∧ f ∈ J R') ∧ IsHomogeneous G' f}) ≤ Submodule.span R ((algebraMap K' K'') ''
      {f | ∃ R' ∈ X, Dominates (comapBase R) R' ∧ f ∈ J R'})) hx
    rintro _ ⟨f, ⟨h, -⟩, rfl⟩; exact ⟨f, h, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators.exists_isHomogeneous_generator_of_pullToExtension_eq_spanIn [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K''} (hloc : IsLocalSubalgebra R) {j : ℕ}
    {X : PointSpace k K'} {G' : TorusGrading k K' j} (hX : G'.IsCoveredByHomogeneousCharts X) {J : IdealSheaf k K'} (hJ : G'.IsHomogeneousIdeal X J) {m : K'}
    (hm : algebraMap K' K'' m ≠ 0) (h1 : pullToExtension X J R = spanIn R {algebraMap K' K'' m}) :
    ∃ f, IsHomogeneous G' f ∧ algebraMap K' K'' f ≠ 0 ∧ spanIn R {algebraMap K' K'' f} = spanIn R {algebraMap K' K'' m} := by
  rw [pullToExtension_eq_spanIn_image_isHomogeneous hX hJ] at h1
  obtain ⟨t, ⟨f, ⟨-, hf⟩, rfl⟩, ht0, ht⟩ := hB.gen_of_princ hloc hm h1
  exact ⟨f, hf, ht0, ht.symm.trans h1⟩
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators.exists_isUnitIn_mem_piece_last_eq [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ} {s : Fin e → k}
    {t : Fin mt → k} {φ : k →+* k} (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0}
    {N l : ℕ} {X' : FrameOverBase F₀ l K'} {X'' : FrameOverBase F₀ (l + 1) K''} {Nn Dd : IdealSheaf k K'} {r : ℕ} {T : K''}
    {Wp Vp : PointSpace k K''} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp) {R : Subalgebra k K''} (hR : R ∈ Vp) :
    ∃ (u : K'') (m : Fin (l + 1) → ℤ), IsUnitIn R u ∧ u ∈ X''.F.G.pc m ∧ m (Fin.last l) = r := by
  obtain ⟨-, -, -, -, -, -, -, -, hv, ⟨-, hNi, -⟩, ⟨-, hDi, -⟩, -, hVp, -, -, hu, -, -⟩ := H
  have hloc : IsLocalSubalgebra R := by
    obtain ⟨A, -, hRA, -⟩ := hVp.2 R hR; exact (hB.spec_iff.mp hRA).1
  obtain ⟨m₁, m₂, h1, h2, hU⟩ := hu R hR
  have hm₁ : algebraMap K' K'' m₁ ≠ 0 := by
    intro h0; apply hU.2.1; rw [map_div₀, h0, div_zero, zero_mul]
  have hm₂ : algebraMap K' K'' m₂ ≠ 0 := by
    intro h0; apply hU.2.1; rw [map_div₀, h0, zero_div, zero_mul]
  obtain ⟨fN, ⟨a, ha⟩, hN0, hN⟩ := exists_isHomogeneous_generator_of_pullToExtension_eq_spanIn hB hloc X'.F.inv hNi hm₁ h1
  obtain ⟨denomGenerator, ⟨b, hb⟩, hD0, hD⟩ := exists_isHomogeneous_generator_of_pullToExtension_eq_spanIn hB hloc X'.F.inv hDi hm₂ h2
  have hTl : X''.v (Fin.last l) = T := by rw [hv]; exact Fin.snoc_last _ _
  have hT : T ∈ X''.F.G.pc (Pi.single (Fin.last l) 1) := hTl ▸ X''.degv (Fin.last l)
  refine ⟨algebraMap K' K'' denomGenerator / algebraMap K' K'' fN * T ^ r,
    Fin.snoc b 0 + -(Fin.snoc a 0) + r • Pi.single (Fin.last l) 1, ?_, ?_, ?_⟩
  · have e : algebraMap K' K'' denomGenerator / algebraMap K' K'' fN * T ^ r =
        (algebraMap K' K'' denomGenerator / algebraMap K' K'' m₂) * (algebraMap K' K'' m₁ / algebraMap K' K'' fN) *
          (algebraMap K' K'' (m₂ / m₁) * T ^ r) := by
      rw [map_div₀]; field_simp
    rw [e]; exact isUnitIn_mul (isUnitIn_mul (isUnitIn_div_of_spanIn_eq hD0 hm₂ hD) (isUnitIn_div_of_spanIn_eq hm₁ hN0 hN.symm)) hU
  · rw [div_eq_mul_inv]
    exact X''.F.G.mul _ _ _ _ (X''.F.G.mul _ _ _ _ (algebraMap_mem_piece_snoc_zero X' X'' hv hb)
      (X''.F.G.inv _ _ (algebraMap_mem_piece_snoc_zero X' X'' hv ha))) (pow_mem_piece_nsmul _ hT r)
  · simp [Fin.snoc_last]
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductGenerators
