import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LogRegularPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R' R : Subalgebra k K} (c : w.IsCentredAt R') (d : Dominates R' R) : w.IsCentredAt R := by
  refine ⟨d.1.trans c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨d.1 hU.1, hU.2.1, d.1 hU.2.2⟩
  · intro h
    exact (d.2 ⟨hf, h⟩).2

theorem dominates_antisymm {R S : Subalgebra k K} (h1 : Dominates R S) (h2 : Dominates S R) : R = S :=
  le_antisymm h2.1 h1.1

theorem dominates_trans {S R' R : Subalgebra k K} (h1 : Dominates S R') (h2 : Dominates R' R) : Dominates S R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isChartPoint_of_mem (hVa : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsChartPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hVa.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVa : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hVa.pt hW hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hb hRA

theorem eq_of_dominates_of_isNormalVariety (hVa : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R₁ R₂ S : Subalgebra k K}
    (h1 : R₁ ∈ W) (h2 : R₂ ∈ W) (hS : IsLocalSubalgebra S) (d1 : Dominates S R₁) (d2 : Dominates S R₂) : R₁ = R₂ :=
  hVa.dom_eq hW h1 h2 hS d1 d2

theorem isMonomialIdealAt_pullback_of_dominates (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) {X V : PointSpace k K} (hX : IsNormalVariety X) (hV : IsNormalVariety V)
    {π mm : IdealSheaf k K} {R S : Subalgebra k K} (hR : R ∈ V) (hRX : ∃ Rx ∈ X, Dominates R Rx) (hS : IsLocalSubalgebra S)
    (hSR : Dominates S R) (hm : IsMonomialIdealAt (pullback X π) mm R) : IsMonomialIdealAt (pullback X π) (pullback V mm) S := by
  obtain ⟨Rx, hRx, dRx⟩ := hRX
  have hRl : IsLocalSubalgebra R := isLocalSubalgebra_of_mem hb hVa hV hR
  have hPR : pullback X π R = spanIn R (π Rx) := hI.pull_at hX hRx hRl dRx
  have hPS : pullback X π S = spanIn S (π Rx) := hI.pull_at hX hRx hS (dominates_trans hSR dRx)
  have hJS : pullback V mm S = spanIn S (mm R) := hI.pull_at hV hR hS hSR
  have key : ∀ m ∈ boundaryMonoid (pullback X π) R, m ∈ boundaryMonoid (pullback X π) S := by
    intro m hmM
    refine ⟨hSR.1 hmM.1, hmM.2.1, ?_⟩
    rw [hPS]
    intro x hx
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mem_and_exists_pow_mem_of_mem_span S (Submodule.span S {m}) (fun y hy => by
      have hy' : y ∈ pullback X π R := by rw [hPR]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R _ hy
      obtain ⟨hyR, n, hn⟩ := hmM.2.2 hy'
      exact ⟨hSR.1 hyR, n, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_le hSR.1 _ hn⟩) x hx
  unfold IsMonomialIdealAt
  rw [hJS]
  apply Set.Subset.antisymm
  · have e : spanIn S (mm R) = spanIn S (mm R ∩ boundaryMonoid (pullback X π) R) := by
      conv_lhs => rw [hm]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hSR.1 _
    conv_lhs => rw [e]
    apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono
    intro x hx
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn S _ hx.1, key x hx.2⟩
  · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset Set.inter_subset_left

end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isAdmissibleIdeal_of_isInvariantMonomialIdeal (hVa : VarietyProperties k) (hI : IdealSheafProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V : PointSpace k K} {m : IdealSheaf k K}
    (hV : IsNormalVariety V) (h : IsInvariantMonomialIdeal F V m) : F.IsAdmissibleIdeal V m := by
  refine ⟨h.1, h.2.1, fun R hR => Domination.subset_radicalIn_of_isMonomialIdealAt (h.2.2 R hR) ?_⟩
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (Domination.isOpenSubspace_self hVa hV) h.1 hR
  exact ⟨f, by rw [hT]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R T hfT, hf0⟩

theorem isNormalVariety_of_isRegularInvariantOpenOfModel (hM : ModelProperties k) (hVa : VarietyProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K}
    (hl : IsRegularInvariantOpenOfModel F I V) : IsNormalVariety V :=
  hVa.openVar K V (normalizedBlowup F.X I) ((hM.var ⟨I, hl.1, rfl⟩).1) hl.2.1 hl.2.2.1

theorem exists_mem_normalizedBlowup_isCentredAt (hM : ModelProperties k) (hN : NormalizedBlowupProperties k) (hp : ValuativePointProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K}
    {V : PointSpace k K} {mm : IdealSheaf k K} (hl : IsRegularInvariantOpenOfModel F I V) (hmm : F.IsAdmissibleIdeal V mm) {w : LocalSeminorm k K} (hw : w ∈ F.tube V) :
    ∃ R ∈ normalizedBlowup V mm, w.IsCentredAt R := by
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hl.1, rfl⟩
  have hWv := (hM.var hW).1
  obtain ⟨hJq, hJeq⟩ := hM.closeUp K j F (normalizedBlowup F.X I) V mm hW hl.2.1 hl.2.2.1 hl.2.2.2.1 hmm
  have hW' := hM.isModel_blowup hW hJq
  have hwX : w ∈ F.tube F.X := by
    obtain ⟨h1, h2, R, hR, c⟩ := hw
    rw [← (hM.var hW).2.2.2.2.1]
    exact ⟨h1, h2, R, hl.2.1.1 hR, c⟩
  obtain ⟨R, ⟨hR, c⟩, -⟩ := hM.centre hW' hwX
  obtain ⟨R₀, hR₀, d⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hR
  obtain ⟨-, -, Rv, hRv, cv⟩ := hw
  have e : R₀ = Rv := hp.cen_uniq hWv hR₀ (hl.2.1.1 hRv) (isCentredAt_of_dominates c d) cv
  subst e
  refine ⟨R, ?_, c⟩
  rw [← hN.congr (fun R hR => hJeq R hR), (hN.res hWv hJq.1 hl.2.1).1]
  exact ⟨hR, R₀, hRv, d⟩

theorem normalizedBlowup_restrict_eq_normalizedBlowup_pullback (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) {V C : PointSpace k K}
    {mz : IdealSheaf k K} (hV : IsNormalVariety V) (hC : IsNormalVariety C) (hCV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver C V) (hmz : IsCoherentIdeal V mz)
    (hZC : ∀ R₂ ∈ normalizedBlowup V mz, ∀ R, IsLocalSubalgebra R → Dominates R R₂ → (∃ Rc ∈ C, Dominates R Rc) →
      ∃ Rc ∈ C, Dominates R₂ Rc) :
    {R' ∈ normalizedBlowup V mz | ∃ R ∈ C, Dominates R' R} = normalizedBlowup C (pullback V mz) := by
  have hCo := Domination.isOpenSubspace_self hVa hC
  have hq : IsCoherentIdeal C (pullback V mz) := (hI.pull_idl hV hCo hCV hmz).1
  obtain ⟨hZv, -, hZp, -⟩ := hN.var hV hmz
  obtain ⟨hBv, -, hBp, -⟩ := hN.var hC hq
  have pp : ∀ S, IsLocalSubalgebra S → (∃ R' ∈ C, Dominates S R') → pullback C (pullback V mz) S = pullback V mz S :=
    fun S hS h => hI.pull_pull hV hC hCV hS h
  have ha : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver {R' ∈ normalizedBlowup V mz | ∃ R ∈ C, Dominates R' R} (normalizedBlowup C (pullback V mz)) := by
    apply (hN2.over_iff hC hq
      (fun R (hR : R ∈ {R' ∈ normalizedBlowup V mz | ∃ R ∈ C, Dominates R' R}) =>
        isChartPoint_of_mem hVa hZv hR.1)
      (fun R (hR : R ∈ {R' ∈ normalizedBlowup V mz | ∃ R ∈ C, Dominates R' R}) => hR.2)).1
    intro R hR
    obtain ⟨g, hg⟩ := hZp R hR.1
    exact ⟨g, by rw [pp R (isLocalSubalgebra_of_mem hb hVa hZv hR.1) hR.2]; exact hg⟩
  have hBC : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup C (pullback V mz)) V := fun R hR => by
    obtain ⟨Rc, hRc, d⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hR
    obtain ⟨Rv, hRv, d'⟩ := hCV Rc hRc
    exact ⟨Rv, hRv, dominates_trans d d'⟩
  have hb' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup C (pullback V mz)) (normalizedBlowup V mz) := by
    apply (hN2.over_iff hV hmz (fun R hR => isChartPoint_of_mem hVa hBv hR) hBC).1
    intro R hR
    obtain ⟨g, hg⟩ := hBp R hR
    exact ⟨g, by rw [← pp R (isLocalSubalgebra_of_mem hb hVa hBv hR) (Domination.exists_mem_dominates_of_mem_normalizedBlowup hR)]; exact hg⟩
  ext R
  constructor
  · intro hR
    obtain ⟨R₁, hR₁, d1⟩ := ha R hR
    obtain ⟨R₂, hR₂, d2⟩ := hb' R₁ hR₁
    have e : R = R₂ := Domination.eq_of_dominates hb hVa hZv hR.1 hR₂ (dominates_trans d1 d2)
    subst e
    have e' : R = R₁ := dominates_antisymm d1 d2
    rw [e']
    exact hR₁
  · intro hR
    obtain ⟨R₂, hR₂, d2⟩ := hb' R hR
    have hRl := isLocalSubalgebra_of_mem hb hVa hBv hR
    obtain ⟨Rc, hRc, dc⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hR
    obtain ⟨Rc', hRc', dc'⟩ := hZC R₂ hR₂ R hRl d2 ⟨Rc, hRc, dc⟩
    obtain ⟨R₅, hR₅, d5⟩ := ha R₂ ⟨hR₂, Rc', hRc', dc'⟩
    have e : R = R₅ := Domination.eq_of_dominates hb hVa hBv hR hR₅ (dominates_trans d2 d5)
    subst e
    have e' : R₂ = R := dominates_antisymm d5 d2
    rw [← e']
    exact ⟨hR₂, Rc', hRc', dc'⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization
