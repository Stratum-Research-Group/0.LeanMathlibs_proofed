import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.UnitFaceOfGeneralization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace UnitFaces

def NonunitMonomialsMemRadical {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K)
  (R : Subalgebra vk.integer K), IsPoint R → ∀ C : LogCoordinates R (π R),
  nonunitsIn R ∩ monomials π R ⊆ radical R {f | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ C.monoid ∧ f = monomialTerm C.e q}

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem radical_span (R : Subalgebra vk.integer K) (S : Set K) : radical R (span R S) = radical R S := by
  ext x
  simp only [radical, span, Submodule.span_eq]

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem span_subset_nonunitsIn (hB : SpecLocalizationProperties vk) {R R' : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : R ≤ R') {S : Set K}
    (hS : S ⊆ nonunitsIn R') : span R S ⊆ nonunitsIn R' := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  have hsp : ∀ u ∈ nonunitsIn R', ∀ v ∈ nonunitsIn R', u + v ∈ nonunitsIn R' := fun u hu v hv => by
    rw [← hB.nonU_add hR']
    exact add_mem (Submodule.subset_span hu) (Submodule.subset_span hv)
  have hsm : ∀ a ∈ R', ∀ v ∈ nonunitsIn R', a * v ∈ nonunitsIn R' := fun a ha v hv => by
    rw [← hB.nonU_add hR']
    have : (⟨a, ha⟩ : R') • v = a * v := Subalgebra.smul_def _ _
    rw [← this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact ⟨R'.zero_mem, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy => exact hsp x hx y hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact hsm _ (h a.2) x hx

theorem mem_nonunitsIn_of_pow_mem {R' : Subalgebra vk.integer K} {m : K} (hm : m ∈ R') {n : ℕ} (h : m ^ n ∈ nonunitsIn R') : m ∈ nonunitsIn R' :=
  ⟨hm, fun hU => h.2 (isUnitIn_pow hU n)⟩

def unitFace {r : ℕ} (Q : Set (k × (Fin r → ℤ))) : Set (k × (Fin r → ℤ)) := {q | q ∈ Q ∧ q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∈ Q}

theorem isNonzeroFace_unitFace {r m : ℕ} (t : Fin m → Fin r → kˣ) : MonomialFaces.IsNonzeroFace vk (polytopeMonoid vk t) (unitFace (polytopeMonoid vk t)) := by
  refine ⟨fun u hu => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hu, fun a => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.zero_mem_polytopeMonoid a, fun a ha b hb => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid ha hb,
    fun q hq => hq.2.1, fun a ha b hb hab => ?_⟩
  have ha0 : a.1 ≠ 0 := fun h0 => hab.2.1 (by simp [h0])
  have hb0 : b.1 ≠ 0 := fun h0 => hab.2.1 (by simp [h0])
  refine ⟨ha, ha0, ?_⟩
  have := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hb hab.2.2
  have e : ((b.1 * ((a.1 * b.1, a.2 + b.2) : k × (Fin r → ℤ)).1⁻¹, b.2 + -((a.1 * b.1, a.2 + b.2) : k × (Fin r → ℤ)).2) :
      k × (Fin r → ℤ)) = (a.1⁻¹, -a.2) := by
    refine Prod.ext ?_ ?_
    · show b.1 * (a.1 * b.1)⁻¹ = a.1⁻¹
      field_simp
    · show b.2 + -(a.2 + b.2) = -a.2
      abel
  rw [← e]; exact this

theorem one_zero_mem_unitFace {r m : ℕ} (t : Fin m → Fin r → kˣ) : ((1 : k), (0 : Fin r → ℤ)) ∈ unitFace (polytopeMonoid vk t) :=
  ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, one_ne_zero, by simpa using (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid (vk := vk) (t := t))⟩

theorem mul_mem_unitFace {r m : ℕ} (t : Fin m → Fin r → kˣ) : ∀ a ∈ unitFace (polytopeMonoid vk t), ∀ b ∈ unitFace (polytopeMonoid vk t),
    (a.1 * b.1, a.2 + b.2) ∈ unitFace (polytopeMonoid vk t) := by
  intro a ha b hb
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  have := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid ha.2.2 hb.2.2
  have e : (((a.1 * b.1)⁻¹, -(a.2 + b.2)) : k × (Fin r → ℤ)) = (a.1⁻¹ * b.1⁻¹, -a.2 + -b.2) := by
    refine Prod.ext ?_ ?_
    · show (a.1 * b.1)⁻¹ = a.1⁻¹ * b.1⁻¹
      rw [mul_inv]
    · show -(a.2 + b.2) = -a.2 + -b.2
      abel
  show (((a.1 * b.1)⁻¹, -(a.2 + b.2)) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t
  rw [e]; exact this

theorem exists_generization_freeParameter_isUnitIn (hB : SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (hR : IsPoint R)
    (C : LogCoordinates R (π R)) (i : Fin C.c) :
    ∃ R' : Subalgebra vk.integer K, R ≤ R' ∧ IsLocalSubalgebra R' ∧ IsUnitIn R' (C.y i) ∧
      ∀ q ∈ C.monoid, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ C.monoid → monomialTerm C.e q ∈ nonunitsIn R' := by
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  set m : K := algebraMap k K ϖ with hm
  have hmA : m ∈ A := A.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  let π' : IdealSheaf vk K := fun R' => span R' {m}
  let C' : LogCoordinates R (π' R) := { C with bdry := ⟨ϖ, hϖ0, hϖ1, radical_span R {m}⟩ }
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ :=
    hG K π' A R hA hRA ⟨{m}, Set.finite_singleton m, Set.singleton_subset_iff.mpr hmA, fun _ _ => rfl⟩ C'
  obtain ⟨hBc, hBspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRB : R ∈ spec (away A s) := by rw [hBspec]; exact ⟨hRA, hsU⟩
  obtain ⟨-, -, ⟨hPB, het⟩, hind, -⟩ := hLC
  obtain ⟨p, hp, hRp⟩ := hRB
  subst hRp
  have hPB' : monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W ≤ away A s := hPB
  have het' : IsEtaleInclusion (monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W) (away A s) hPB' := het
  have hind' : LogMonomialsLinearIndependent (k := k) C.e C.monoid C.y C.W := hind
  obtain ⟨q, hqp, hq, hmem, hy⟩ := MonomialFaces.exists_le_isPrime_monomialTerm_mem_iff_not_mem_face hPB' het' hind' (isNonzeroFace_unitFace C.t) (one_zero_mem_unitFace C.t) (mul_mem_unitFace C.t) hp
    (fun a ha hU => by
      have h0 : a.1 ≠ 0 := fun h0 => hU.2.1 (by simp [monomialTerm, h0])
      refine ⟨ha, h0, ?_⟩
      by_contra hu
      exact (LogChartsNearGoodPoints.monomialTerm_mem_nonunitsIn_of_inv_not_mem_monoid C ha h0 hu).2 hU)
  refine ⟨localizationAt (away A s) q, MonomialFaces.localizationAt_antitone hqp, (hB.spec_iff.mp ⟨q, hq, rfl⟩).1, isUnitIn_localizationAt (hy i), ?_⟩
  intro a ha h0 hu
  have hmq := (hmem a ha).2 (fun h => hu h.2.2)
  exact ⟨le_localizationAt (away A s) q (hPB' (MonomialFaces.monomialTerm_mem_monoidTermAlgebra ha)), MonomialFaces.not_isUnitIn_localizationAt_of_mem hq hmq⟩
end UnitFaces
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
