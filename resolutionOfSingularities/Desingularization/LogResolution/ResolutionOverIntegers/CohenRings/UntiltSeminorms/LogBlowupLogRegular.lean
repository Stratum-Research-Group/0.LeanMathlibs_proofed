import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupSequences
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.LogRegularNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood
universe u
variable {Λ : Type u} [CommRing Λ] {mm : ℕ} {t : Fin mm → Λ}

theorem logRegularPrincipalOfNormalizedBlowup_of_logBlowupPoint (hb : ChartAxioms Λ) (hi : IdealSheafProperties Λ) (hv : VarietyProperties Λ) (hn : NormalizedBlowupProperties Λ) (hlb : IsLogRegularOfLogBlowupPoint Λ t) :
    LogRegularPrincipalOfNormalizedBlowup Λ t := by
  intro K _ _ _ j F hsc W V m hW hVW hgood hm hmono R' hR'
  obtain ⟨J, ⟨hJ, -, -⟩, rfl⟩ := hW
  have hWv : IsNormalVariety (normalizedBlowup F.X J) := (hn.var F.var hJ).1
  have hR'0 := hR'
  obtain ⟨R, hRV, jj, -, -, A, rfl, -, hdom⟩ := hR'
  have hVv : IsNormalVariety V := hv.openVar K V _ hWv hVW ⟨R, hRV⟩
  obtain ⟨⟨C⟩, g, hg⟩ := hgood R hRV
  obtain ⟨R0, hR0, -, -, -, -, -, -, hRR0⟩ := hVW.1 hRV
  have hptR : IsChartPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := hVW.2 R hRV
    exact ⟨A, hA, hRA⟩
  have hptR' : IsChartPoint R' := by
    obtain ⟨A, hA, hRA, -⟩ := hv.pt (hn.var hVv hm).1 hR'0
    exact ⟨A, hA, hRA⟩
  have hlocR := (hb.pt hptR).1
  have hlocR' := (hb.pt hptR').1
  have e1 : pullback F.X F.π R = spanIn R (F.π R0) := hi.pull_at F.var hR0 hlocR hRR0
  have e2 : pullback F.X F.π R' = spanIn R' (F.π R0) := hi.pull_at F.var hR0 hlocR' (dominates_trans hdom hRR0)
  have e3 : pullback F.X F.π R' = spanIn R' (pullback F.X F.π R) := by rw [e2, e1, spanIn_spanIn_of_le hdom.1]
  have hnoeth : IsNoetherianRing R := (hb.pt hptR).2.2.2.1
  obtain ⟨T, hTsub, hTfin, hTspan⟩ :=
    hb.fin_span (A := R) (S := m R ∩ boundaryMonoid (pullback F.X F.π) R) hnoeth (fun x hx => hx.2.1)
  have hmR : m R = spanIn R T := by rw [hTspan]; exact hmono R hRV
  have hex : ∀ t ∈ T, ∃ a, a ∈ C.Q ∧ ∃ u, IsUnitIn R u ∧ t = u * LocalToricChart.monomial C.e a := by
    intro t ht
    obtain ⟨-, h1, h2, h3⟩ := hTsub ht
    exact C.mono t h1 h2 h3
  choose! ex hexQ u hu hteq using hex
  have hmR' : m R = spanIn R ((fun t => LocalToricChart.monomial C.e (ex t)) '' T) :=
    hmR.trans (spanIn_eq_spanIn_image_of_unit_mul _ (fun t ht => ⟨u t, hu t ht, hteq t ht⟩))
  obtain ⟨s, ⟨t0, ht0, rfl⟩, -, hR's⟩ := (hn.at_pt hVv hm hRV hmR').1 ⟨hR'0, hdom.1⟩
  set l := hTfin.toFinset.toList with hl
  have hlT : ∀ x ∈ l, x ∈ T := fun x hx => by
    rw [hl, Finset.mem_toList, Set.Finite.mem_toFinset] at hx; exact hx
  set q : ℕ → Fin C.r → ℤ := consSeq (ex t0) (fun i => ex (l.getD i t0)) with hq
  have hqQ : ∀ i, q i ∈ C.Q := by
    intro i
    cases i with
    | zero => exact hexQ t0 ht0
    | succ i => exact hexQ _ (list_getD_mem_of_forall_mem hlT ht0 i)
  have hset : (fun f => f / LocalToricChart.monomial C.e (ex t0)) '' ((fun t => LocalToricChart.monomial C.e (ex t)) '' T) =
      (fun i => LocalToricChart.monomial C.e (q i - q 0)) '' Set.Iic l.length := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have htl : t ∈ l := by rw [hl, Finset.mem_toList, Set.Finite.mem_toFinset]; exact ht
      obtain ⟨i, hi, hli⟩ := List.getElem_of_mem htl
      refine ⟨i + 1, by simp only [Set.mem_Iic]; omega, ?_⟩
      simp only [hq, consSeq_zero, consSeq_succ]
      rw [List.getD_eq_getElem _ _ hi, hli, monomial_sub]
    · rintro ⟨i, -, rfl⟩
      cases i with
      | zero => exact ⟨_, ⟨t0, ht0, rfl⟩, by simp only [hq, consSeq_zero]; rw [monomial_sub]⟩
      | succ i =>
        exact ⟨_, ⟨l.getD i t0, list_getD_mem_of_forall_mem hlT ht0 i, rfl⟩, by simp only [hq, consSeq_zero, consSeq_succ]; rw [monomial_sub]⟩
  have hspec : R' ∈ spec (normalization (Algebra.adjoin Λ ((R : Set K) ∪
      (fun i => LocalToricChart.monomial C.e (q i - q 0)) '' Set.Iic l.length))) := by
    unfold normalizedBlowupChart at hR's; rw [hset] at hR's; exact hR's
  have hπsub : pullback F.X F.π R ⊆ R := by
    rw [e1]
    refine spanIn_subset_of_subset (fun x hx => hRR0.1 ?_)
    have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ h => hv.pt F.var h⟩
    exact (hi.at_pt hXX F.idl hR0).1 hx
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hVW.2 R hRV
  have hOver : LiesOver V F.X := fun R₁ hR₁ => by
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hR₁₂⟩ := hVW.1 hR₁
    exact ⟨R₂, hR₂, hR₁₂⟩
  have hπV : IsCoherentIdeal V (pullback F.X F.π) := (hi.pull_idl F.var (LocalToricChart.isOpenSubspace_self hv hVv) hOver F.idl).1
  obtain ⟨S₀, hS₀f, hS₀A, -, hgen₀⟩ := hπV A₀ hA₀ hA₀V
  have hgood' : IsLogRegular (pullback F.X F.π) R' :=
    hlb K (pullback F.X F.π) A₀ R R' F.p F.p_prime F.p_nonunit hA₀ hRA₀ ⟨S₀, hS₀f, hS₀A, hgen₀⟩
      (fun R₁ hR₁ => by
        obtain ⟨R₂, hR₂, hd⟩ := hOver R₁ (hA₀V hR₁)
        exact Submodule.subset_span ⟨R₂, hR₂, hd, F.pπ R₂ hR₂⟩)
      (fun R₁ hR₁ i => by
        obtain ⟨R₂, hR₂, hd⟩ := hOver R₁ (hA₀V hR₁)
        exact Submodule.subset_span ⟨R₂, hR₂, hd, hsc R₂ hR₂ i⟩)
      (fun R₁ hR₁ => (hgood R₁ (hA₀V hR₁)).1) hptR' (fun f hf => by rw [e3]; exact subset_spanIn _ _ hf)
      e3.subset ⟨g, hg⟩ C q l.length hqQ hspec
  refine ⟨hgood', g, ?_⟩
  rw [e3, hg, spanIn_spanIn_of_le hdom.1]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.LogRegularNormalizedBlowup
