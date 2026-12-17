import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealCosupport
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientPrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealProductNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealNorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

namespace HomogeneousGeneratorUnits
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousGeneratorUnits.isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousGeneratorUnits.isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousGeneratorUnits.isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {a b : K} (ha : a ≠ 0) (h : spanIn R {a} = spanIn R {b}) :
    IsUnitIn R (a / b) := by
  have hb : b ≠ 0 := by
    rintro rfl
    have : a ∈ spanIn R {(0 : K)} := by
      have ha' : a ∈ spanIn R {a} := (Submodule.subset_span (Set.mem_singleton a) : a ∈ Submodule.span R {a})
      rwa [h] at ha'
    obtain ⟨c, -, hc⟩ := WeightIdealValueSet.mem_spanIn_singleton_iff.1 this
    exact ha (by rw [hc, mul_zero])
  have ha' : a ∈ spanIn R {a} := (Submodule.subset_span (Set.mem_singleton a) : a ∈ Submodule.span R {a})
  have hb' : b ∈ spanIn R {b} := (Submodule.subset_span (Set.mem_singleton b) : b ∈ Submodule.span R {b})
  rw [h] at ha'
  rw [← h] at hb'
  obtain ⟨c, hc, hac⟩ := WeightIdealValueSet.mem_spanIn_singleton_iff.1 ha'
  obtain ⟨c', hc', hbc⟩ := WeightIdealValueSet.mem_spanIn_singleton_iff.1 hb'
  have e1 : a / b = c := by rw [hac, mul_div_assoc, div_self hb, mul_one]
  have e2 : (a / b)⁻¹ = c' := by rw [inv_div, hbc, mul_div_assoc, div_self ha, mul_one]
  exact ⟨e1 ▸ hc, div_ne_zero ha hb, e2 ▸ hc'⟩
end
end HomogeneousGeneratorUnits

namespace HomogeneousGeneratorUnits
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousGeneratorUnits.algebraMap_mem_spanIn_image_of_le_comapBase {R₀ : Subalgebra k K'} {R : Subalgebra k K''} (hd : R₀ ≤ comapBase R) {S : Set K'} {x : K'}
    (hx : x ∈ spanIn R₀ S) : algebraMap K' K'' x ∈ spanIn R ((algebraMap K' K'') '' S) := by
  change x ∈ Submodule.span R₀ S at hx
  change _ ∈ Submodule.span R _
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ a b => rw [map_add]; exact add_mem a b
  | smul c y _ a =>
    have hc : algebraMap K' K'' (c : K') ∈ R := hd c.2
    change algebraMap K' K'' ((c : K') * y) ∈ _
    rw [map_mul]
    exact Submodule.smul_mem _ (⟨_, hc⟩ : R) a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousGeneratorUnits.exists_homogeneous_generator_isUnitIn {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') {J : IdealSheaf k K'} (hJ : X'.F.G.IsHomogeneousIdeal X'.F.X J)
    {R : Subalgebra k K''} (hL : IsLocalSubalgebra R) {m : K'} (hm : m ≠ 0)
    (hgen : pullToExtension X'.F.X J R = spanIn R {algebraMap K' K'' m}) :
    ∃ s : K', (∃ a, s ∈ X'.F.G.pc a) ∧ IsUnitIn R (algebraMap K' K'' m / algebraMap K' K'' s) := by
  classical
  set H : Set K'' := (algebraMap K' K'') '' {s | (∃ a, s ∈ X'.F.G.pc a) ∧
    ∃ R₀ ∈ X'.F.X, Dominates (comapBase R) R₀ ∧ s ∈ J R₀} with hHdef
  have hHsub : spanIn R H = pullToExtension X'.F.X J R := by
    apply Set.Subset.antisymm
    · intro x hx
      refine (Submodule.span_mono (R := R) ?_) hx
      rintro _ ⟨s, ⟨-, R₀, hR₀, hd, hs⟩, rfl⟩
      exact ⟨s, ⟨R₀, hR₀, hd, hs⟩, rfl⟩
    · intro x hx
      refine (Submodule.span_le (R := R) (p := Submodule.span R H)).2 ?_ hx
      rintro _ ⟨f, ⟨R₀, hR₀, hd, hf⟩, rfl⟩
      obtain ⟨A, hA, hAi, hR₀A, hAX⟩ := X'.F.inv R₀ hR₀
      obtain ⟨S, hSA, hShom, hSJ⟩ := hJ A hA hAi hAX
      have hf' : f ∈ spanIn R₀ S := by rw [← hSJ R₀ hR₀A]; exact hf
      have h1 := algebraMap_mem_spanIn_image_of_le_comapBase (R := R) hd.1 hf'
      have h2 : (algebraMap K' K'') '' S ⊆ H := by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨s, ⟨hShom s hs, R₀, hR₀, hd, ?_⟩, rfl⟩
        rw [hSJ R₀ hR₀A]
        exact (Submodule.subset_span hs : s ∈ Submodule.span R₀ S)
      exact (Submodule.span_mono h2) h1
  have hι : algebraMap K' K'' m ≠ 0 := (map_ne_zero _).2 hm
  obtain ⟨t, ⟨s, ⟨hsh, -⟩, rfl⟩, ht0, hts⟩ := TorusQuotientPrincipal.exists_mem_spanIn_eq_spanIn_singleton hL hι (hHsub.trans hgen)
  refine ⟨s, hsh, isUnitIn_div_of_spanIn_eq hι ?_⟩
  rw [← hgen, ← hHsub, hts]
end
end HomogeneousGeneratorUnits

namespace HomogeneousGeneratorUnits
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousGeneratorUnits.algebraMap_mem_homogeneousComponent_snoc_zero {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''}
    (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) {a : Fin l → ℤ} {s : K'}
    (hs : s ∈ X'.F.G.pc a) : algebraMap K' K'' s ∈ X''.F.G.pc (Fin.snoc a 0) := by
  obtain ⟨h, rfl⟩ := GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X' hs
  have hprod := GradedPieceMonomials.prod_zpow_mem_piece X''.F.G X''.v X''.degv (Fin.snoc a 0)
  rw [Fin.prod_univ_castSucc] at hprod
  simp only [Fin.snoc_castSucc, Fin.snoc_last, zpow_zero, mul_one, hv] at hprod
  have h0 := X''.deg0 h
  have := X''.F.G.mul _ _ _ _ h0 hprod
  rw [zero_add] at this
  rw [map_mul, ← IsScalarTower.algebraMap_apply, map_prod]
  simpa only [map_zpow₀] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousGeneratorUnits.snoc_zero_add_neg_snoc_zero_add_snoc {l : ℕ} (a b : Fin l → ℤ) (r : ℤ) :
    (Fin.snoc a 0 : Fin (l + 1) → ℤ) + -(Fin.snoc b 0 : Fin (l + 1) → ℤ) + Fin.snoc (0 : Fin l → ℤ) r =
      Fin.snoc (a - b) r := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [sub_eq_add_neg]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousGeneratorUnits.exists_isUnitIn_mem_piece_snoc (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ} {s : Fin e → k}
    {t : Fin mt → k} {φ : k →+* k} {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ}
    {X' : FrameOverBase F₀ l K'} {X'' : FrameOverBase F₀ (l + 1) K''} {Nn Dd : IdealSheaf k K'} {r : ℕ} {T : K''} {Wp Vp : PointSpace k K''}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp) :
    ∀ R ∈ Vp, ∃ (d : Fin l → ℤ) (u : K''), u ∈ X''.F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R u := by
  obtain ⟨-, -, -, -, -, -, -, -, hv, ⟨-, hNi, -⟩, ⟨-, hDi, -⟩, -, hVp, -, -, hu, -, -⟩ := H
  intro R hR
  obtain ⟨m₁, m₂, h1, h2, hU⟩ := hu R hR
  obtain ⟨A, -, hRA, -⟩ := hVp.2 R hR
  have hL : IsLocalSubalgebra R := CoherentIdeal.isLocalSubalgebra_of_mem_spec hB hRA
  have hne : algebraMap K' K'' (m₂ / m₁) ≠ 0 := fun h0 => hU.2.1 (by rw [h0, zero_mul])
  have hm₁ : m₁ ≠ 0 := fun h0 => hne (by rw [h0, div_zero, map_zero])
  have hm₂ : m₂ ≠ 0 := fun h0 => hne (by rw [h0, zero_div, map_zero])
  obtain ⟨s₁, ⟨a₁, hs₁⟩, hc₁⟩ := exists_homogeneous_generator_isUnitIn X' hNi hL hm₁ h1
  obtain ⟨s₂, ⟨a₂, hs₂⟩, hc₂⟩ := exists_homogeneous_generator_isUnitIn X' hDi hL hm₂ h2
  have hT : T ∈ X''.F.G.pc (Pi.single (Fin.last l) 1) := by
    have := X''.degv (Fin.last l); rwa [hv, Fin.snoc_last] at this
  refine ⟨a₂ - a₁, algebraMap K' K'' s₂ * (algebraMap K' K'' s₁)⁻¹ * T ^ r, ?_, ?_⟩
  · rw [← snoc_zero_add_neg_snoc_zero_add_snoc]
    exact X''.F.G.mul _ _ _ _ (X''.F.G.mul _ _ _ _ (algebraMap_mem_homogeneousComponent_snoc_zero X' X'' hv hs₂)
      (X''.F.G.inv _ _ (algebraMap_mem_homogeneousComponent_snoc_zero X' X'' hv hs₁))) (WeightIdealValueSet.pow_mem_homogeneousComponent_snoc X''.F.G hT r)
  · have hs₁0 : algebraMap K' K'' s₁ ≠ 0 := fun h0 => hc₁.2.1 (by rw [h0, div_zero])
    have hs₂0 : algebraMap K' K'' s₂ ≠ 0 := fun h0 => hc₂.2.1 (by rw [h0, div_zero])
    have hι₁ : algebraMap K' K'' m₁ ≠ 0 := (map_ne_zero _).2 hm₁
    have hι₂ : algebraMap K' K'' m₂ ≠ 0 := (map_ne_zero _).2 hm₂
    have key : algebraMap K' K'' s₂ * (algebraMap K' K'' s₁)⁻¹ * T ^ r =
        algebraMap K' K'' (m₂ / m₁) * T ^ r * (algebraMap K' K'' m₁ / algebraMap K' K'' s₁) *
          (algebraMap K' K'' m₂ / algebraMap K' K'' s₂)⁻¹ := by
      rw [map_div₀]; field_simp
    rw [key]
    exact isUnitIn_mul (isUnitIn_mul hU hc₁) (isUnitIn_inv hc₂)
end
end HomogeneousGeneratorUnits

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
