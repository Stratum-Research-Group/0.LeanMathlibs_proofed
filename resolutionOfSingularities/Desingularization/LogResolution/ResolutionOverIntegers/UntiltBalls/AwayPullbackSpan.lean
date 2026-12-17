import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span R' (spanIn R S) := hx
    refine (Submodule.span_le.2 (fun y hy => ?_)) hx'
    have hy' : y ∈ Submodule.span R S := hy
    show y ∈ Submodule.span R' S
    refine Submodule.span_induction (fun z hz => Submodule.subset_span hz) (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb) (fun c a _ ha => ?_) hy'
    have hca : c • a = (⟨(c : K), hle c.2⟩ : R') • a := rfl
    rw [hca]
    exact Submodule.smul_mem _ _ ha
  · intro x hx
    have hx' : x ∈ Submodule.span R' S := hx
    exact (Submodule.span_mono
      (fun y hy => (Submodule.subset_span hy : y ∈ Submodule.span R S))) hx'

theorem mem_spanIn_singleton {R : Subalgebra k K} {a x : K} :
    x ∈ spanIn R {a} ↔ ∃ c ∈ R, x = c * a := by
  show x ∈ Submodule.span R {a} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

end

theorem exists_away_pullback_eq_spanIn_singleton {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [IsNoetherianRing k]
    {j : ℕ} (F : EquivariantBoundaryVariety k K j) {W U : PointSpace k K} (hW : F.IsBlowupModel W) (hU : IsOpenSubspace U W)
    {chart R : Subalgebra k K} (_hA0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart chart) (hA0U : spec chart ⊆ U) (hR : R ∈ spec chart) {m0 : K}
    (_hm0R : m0 ∈ R) (hm0 : pullback F.X F.π R = spanIn R {m0}) :
    ∃ h ∈ chart, IsUnitIn R h ∧ ∀ R' ∈ spec (away chart h), pullback F.X F.π R' = spanIn R' {m0} := by
  classical
  have hB : ChartAxioms k := chartAxioms_of_isNoetherianRing k
  have hG : GradingProperties k := gradingProperties_of_chartAxioms (k := k) hB
  have hV : VarietyProperties k := varietyProperties_of_gradingProperties k hB hG
  have hI : IdealSheafProperties k := idealSheafProperties_of_varietyProperties hB hG hV
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R0, hR0X, -, -, -, -, -, -, hdom⟩ := hU.1 (hA0U hR)
  have hRloc : IsLocalSubalgebra R := (hB.spec_iff.1 hR).1
  obtain ⟨Bc, hBc, hR0B, hBX⟩ := hV.pt F.var hR0X
  obtain ⟨S, hSfin, hSB, -, hSgen⟩ := F.idl Bc hBc hBX
  have hBR0 : Bc ≤ R0 := (hB.spec_iff.1 hR0B).2.1
  have hpullR : pullback F.X F.π R = spanIn R S := by
    rw [hI.pull_at F.var hR0X hRloc hdom, hSgen R0 hR0B, spanIn_spanIn_of_le hdom.1]
  rw [hpullR] at hm0
  have hc : ∀ s ∈ S, ∃ c ∈ R, s = c * m0 := fun s hs => by
    have hsm : s ∈ spanIn R {m0} := hm0 ▸ (Submodule.subset_span hs : s ∈ Submodule.span R S)
    exact mem_spanIn_singleton.1 hsm
  choose! c hcR hcs using hc
  have hm0S : m0 ∈ Submodule.span R S := by
    have hmm : m0 ∈ spanIn R {m0} := (Submodule.subset_span rfl : m0 ∈ Submodule.span R {m0})
    rw [← hm0] at hmm
    exact hmm
  obtain ⟨n, dd, gg, hsum⟩ := Submodule.mem_span_set'.1 hm0S
  obtain ⟨G, hG⟩ := hBc.1
  let T : Set K := (G : Set K) ∪ (c '' S) ∪ Set.range (fun i => ((dd i : R) : K))
  have hTfin : T.Finite :=
    ((G.finite_toSet.union (hSfin.image c)).union (Set.finite_range _))
  have hTR : T ⊆ R := by
    rintro t ((ht | ⟨s, hs, rfl⟩) | ⟨i, rfl⟩)
    · exact hBR0.trans hdom.1 (hG ▸ Algebra.subset_adjoin ht)
    · exact hcR s hs
    · exact (dd i).2
  obtain ⟨h, hhA, hhU, hT⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isUnitIn_subset_away hR hTfin hTR
  refine ⟨h, hhA, hhU, fun R' hR' => ?_⟩
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR').1
  have hawR' : away chart h ≤ R' := (hB.spec_iff.1 hR').2.1
  have hTR' : T ⊆ R' := fun t ht => hawR' (hT ht)
  have hBcR' : Bc ≤ R' := by
    rw [← hG, Algebra.adjoin_le_iff]
    exact fun t ht => hTR' (Or.inl (Or.inl ht))
  obtain ⟨R1, ⟨hR1B, hdom1⟩, -⟩ := hB.centre hR'loc hBcR'
  have hR1B' : Bc ≤ R1 := (hB.spec_iff.1 hR1B).2.1
  rw [hI.pull_at F.var (hBX hR1B) hR'loc hdom1, hSgen R1 hR1B, spanIn_spanIn_of_le hdom1.1]
  apply Set.Subset.antisymm
  · intro y hy
    have hy' : y ∈ Submodule.span R' S := hy
    show y ∈ Submodule.span R' {m0}
    refine (Submodule.span_le.2 (fun s hs => ?_)) hy'
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨c s, hTR' (Or.inl (Or.inr ⟨s, hs, rfl⟩))⟩, (hcs s hs).symm⟩
  · intro y hy
    obtain ⟨e, he, rfl⟩ := mem_spanIn_singleton.1 hy
    show e * m0 ∈ Submodule.span R' S
    have hm : m0 ∈ Submodule.span R' S := by
      rw [← hsum]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      have hi : dd i • (gg i : K) =
          (⟨((dd i : R) : K), hTR' (Or.inr ⟨i, rfl⟩)⟩ : R') • (gg i : K) := rfl
      rw [hi]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (gg i).2)
    have hs : e * m0 = (⟨e, he⟩ : R') • m0 := rfl
    rw [hs]
    exact Submodule.smul_mem _ _ hm

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator
