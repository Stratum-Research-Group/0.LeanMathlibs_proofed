import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CenteredLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']

theorem toFun_eq_one_of_isCentredAt_of_isUnitIn {x : LocalSeminorm k K'} {R : Subalgebra k K'} (hc : x.IsCentredAt R) {e : K'} (he : IsUnitIn R e) : x.v e = 1 :=
  le_antisymm (hc.2 e he.1).1 (not_lt.1 (fun h => (hc.2 e he.1).2.1 h he))

theorem le_of_isCentredAt_of_forall_toFun_eq_one (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hp : ValuativePointProperties k) (hV : VarietyProperties k) {W' : PointSpace k K'} (hW'v : IsNormalVariety W')
    {C : Subalgebra k K'} (hCW : spec C ⊆ W') {w' u' : LocalSeminorm k K'} {Rw Ru : Subalgebra k K'} (hRw : Rw ∈ spec C)
    (hRu : Ru ∈ spec C) (hcw : w'.IsCentredAt Rw) (hcu : u'.IsCentredAt Ru) (hCu : C ≤ u'.R) (hCu1 : ∀ c ∈ C, u'.v c ≤ 1)
    (hkey : ∀ b ∈ C, w'.v b = 1 → u'.v b = 1) : Rw ≤ Ru := by
  have hloc := (hB.spec_iff.1 hRw).2
  have hbd : ∀ s ∈ Rw, s ∈ u'.R ∧ u'.v s ≤ 1 := by
    intro s hs
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 s hs
    have hub := hkey b hb (toFun_eq_one_of_isCentredAt_of_isUnitIn hcw hbu)
    obtain ⟨hbi, hvbi⟩ := inv_mem_and_apply_inv_eq_one u' (hCu hb) hub
    have hm : a * b⁻¹ ∈ u'.R := mul_mem (hCu ha) hbi
    rw [div_eq_mul_inv]
    refine ⟨hm, ?_⟩
    rw [u'.mul _ (hCu ha) _ hbi, hvbi, mul_one]
    exact hCu1 a ha
  obtain ⟨R'', hR''s, hc''⟩ := hp.cen_ex (A := Rw) (fun s hs => (hbd s hs).1) (fun s hs => (hbd s hs).2)
  have h2 := (hV.gen hW'v (hCW hRw)).1 hR''s
  have := hp.cen_uniq hW'v h2.1 (hCW hRu) hc'' hcu
  exact this ▸ h2.2

theorem idealNorm_eq_of_isMonomialIdealAt_of_le (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hp : ValuativePointProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W' : PointSpace k K'}
    (hW'v : IsNormalVariety W') {π' I : IdealSheaf k K'} (hIi : IsCoherentIdeal W' I) {w' u' : LocalSeminorm k K'} {Rw Ru : Subalgebra k K'}
    (hRw : Rw ∈ W') (hRu : Ru ∈ W') (hcw : w'.IsCentredAt Rw) (hcu : u'.IsCentredAt Ru) (hle : Rw ≤ Ru)
    (hmono : IsMonomialIdealAt π' I Rw) (hval : ∀ g ∈ boundaryMonoid π' Rw, u'.v g = w'.v g) :
    idealNorm W' I u' = idealNorm W' I w' := by
  have hopen : IsOpenSubspace W' W' := ⟨subset_rfl, fun R hR => hV.pt hW'v hR⟩
  obtain ⟨A, hA, hRwA, -⟩ := hV.pt hW'v hRw
  have hnoeth : IsNoetherianRing Rw := (hB.pt ⟨A, hA, hRwA⟩).2.2.2.1
  have hsub : I Rw ∩ boundaryMonoid π' Rw ⊆ Rw := fun x hx => hx.2.1
  obtain ⟨Tm, hTm, hTmf, hTmspan⟩ := hB.fin_span hnoeth hsub
  have hIw : I Rw = spanIn Rw Tm := by rw [hTmspan]; exact hmono
  obtain ⟨-, -, T0, -, ⟨f0, hf0T, hf0⟩, hT0⟩ := hI.at_pt hopen hIi hRw
  have hf0I : f0 ∈ I Rw := by rw [hT0]; exact Submodule.subset_span hf0T
  have hTne : Tm.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hIw, hne] at hf0I
    have : f0 ∈ (Submodule.span Rw (∅ : Set K')) := hf0I
    rw [Submodule.span_empty, Submodule.mem_bot] at this
    exact hf0 this
  have hTmR : Tm ⊆ Rw := fun x hx => (hTm hx).2.1
  have hIu : I Ru = spanIn Ru Tm := by
    rw [hI.gen hW'v hIi hRw hRu hle, hIw, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hle]
  obtain ⟨⟨g0, hg0T, hg0⟩, hw⟩ := hp.norm hW'v hRw hcw hTmf hTne hTmR hIw
  obtain ⟨⟨g1, hg1T, hg1⟩, hu⟩ := hp.norm hW'v hRu hcu hTmf hTne (hTmR.trans hle) hIu
  apply le_antisymm
  · rw [hg1, hval g1 (hTm hg1T).2]
    exact hw g1 (hTm hg1T).1
  · rw [hg0, ← hval g0 (hTm hg0T).2]
    exact hu g0 (by rw [hIu]; exact Submodule.subset_span hg0T)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase {R : Subalgebra k K'} {f : K} : f ∈ comapBase (K := K) R ↔ algebraMap K K' f ∈ R := by
  show (IsScalarTower.toAlgHom k K K') f ∈ R ↔ _
  rfl

theorem isCentredAt_comapBase_of_restrictsTo {w : LocalSeminorm k K} {w' : LocalSeminorm k K'} (hres : w'.RestrictsTo w) {R : Subalgebra k K'} (hc : w'.IsCentredAt R) :
    w.IsCentredAt (comapBase R) := by
  have hU : ∀ f : K, f ∈ comapBase R → (IsUnitIn (comapBase R) f ↔ IsUnitIn R (algebraMap K K' f)) := by
    intro f hf
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨mem_comapBase.1 h1, (_root_.map_ne_zero _).2 h2, by rw [← map_inv₀]; exact mem_comapBase.1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨hf, fun h => h2 (by rw [h, map_zero]), mem_comapBase.2 (by rw [map_inv₀]; exact h3)⟩
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hres.1]
    intro f hf
    exact mem_comapBase.2 (hc.1 (mem_comapBase.1 hf))
  · rw [hres.2 f, hU f hf]
    exact hc.2 _ (mem_comapBase.1 hf)

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
