import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R S : Subalgebra k K} (hS : w.IsCentredAt S) (h : Dominates S R) : w.IsCentredAt R := by
  refine ⟨h.1.trans hS.1, fun f hf => ⟨(hS.2 f (h.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (h.1 hf)).2]
  exact ⟨fun a b => a ⟨h.1 hf, b.2.1, h.1 b.2.2⟩, fun a => (h.2 ⟨hf, a⟩).2⟩

theorem mem_normalizedBlowup_spec_of_isCentredAt (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) {X O' : PointSpace k K} (hX : IsNormalVariety X) (hO : IsOpenSubspace O' X)
    {J : IdealSheaf k K} (hJ : IsCoherentIdeal O' J) {D : Subalgebra k K} (hD : IsNormalAffineChart D) (hDO : spec D ⊆ O') {T : Set K}
    (hT : ∀ R ∈ spec D, J R = spanIn R T) {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup O' J)
    (hc : w.IsCentredAt R) (hDw : D ≤ w.R) (h1 : ∀ f ∈ D, w.v f ≤ 1) :
    R ∈ normalizedBlowup (spec D) (fun R' => spanIn R' T) := by
  obtain ⟨R₁, hR₁, j, hj, hj0, A, hA, hRA, hdom⟩ := id hR
  have c1 : w.IsCentredAt R₁ := isCentredAt_of_dominates hc hdom
  obtain ⟨R₃, hR₃, c3⟩ := hP.cen_ex hDw h1
  have e : R₁ = R₃ := hP.cen_uniq hX (hO.1 hR₁) (hO.1 (hDO hR₃)) c1 c3
  have hOv : IsNormalVariety O' := hV.openVar K O' X hX hO ⟨R₁, hR₁⟩
  have hopen : IsOpenSubspace (spec D) O' := ⟨hDO, fun R' hR' => ⟨D, hD, hR', subset_rfl⟩⟩
  have hset : normalizedBlowup (spec D) J = {R' ∈ normalizedBlowup O' J | ∃ R ∈ spec D, Dominates R' R} := (hN.res hOv hJ hopen).1
  have hmem : R ∈ normalizedBlowup (spec D) J := by
    rw [hset]; subst e; exact ⟨hR, R₁, hR₃, hdom⟩
  have hcg : normalizedBlowup (spec D) J = normalizedBlowup (spec D) (fun R' => spanIn R' T) :=
    hN.congr (W := spec D) (I := J) (J := fun R' => spanIn R' T) hT
  exact hcg ▸ hmem

theorem exists_pow_mem_spanIn_of_le_radicalIn (hV : VarietyProperties k) (hI : IdealSheafProperties k) {D : Subalgebra k K} (hD : IsNormalAffineChart D) {T : Set K}
    (hTD : T ⊆ D) (hT0 : ∃ f ∈ T, f ≠ 0) {g : K} (hg : g ∈ D)
    (hcos : ∀ R ∈ spec D, spanIn R {g} ⊆ radicalIn R (spanIn R T)) : ∃ M : ℕ, g ^ M ∈ spanIn D T := by
  by_cases hg0 : g = 0
  · refine ⟨1, ?_⟩
    rw [hg0, pow_one]
    exact (Submodule.span D T).zero_mem
  have hW : IsNormalVariety (spec D) := hV.spec_var hD
  have hJ' : IsCoherentIdeal (spec D) (fun R => spanIn R T) :=
    hI.loc (fun R hR => ⟨D, T, hD, hR, ⟨hTD, fun _ _ => rfl⟩, hT0⟩)
  have hπ' : IsCoherentIdeal (spec D) (fun R => spanIn R {g}) :=
    hI.loc (fun R hR => ⟨D, {g}, hD, hR, ⟨by simpa using hg, fun _ _ => rfl⟩, ⟨g, rfl, hg0⟩⟩)
  obtain ⟨M₀, hM⟩ := hI.pow_le hW hJ' hπ' hcos
  refine ⟨M₀, ?_⟩
  have hsec := (hI.sec_gen (A := D) (J := fun R => spanIn R T) ⟨hTD, fun _ _ => rfl⟩).1
  rw [← hsec]
  refine ⟨pow_mem hg _, fun R hR => hM M₀ le_rfl R hR ?_⟩
  show g ^ M₀ ∈ ((Submodule.span R (spanIn R {g})) ^ M₀ : Submodule R K)
  have hg1 : g ∈ Submodule.span R (spanIn R {g}) :=
    Submodule.subset_span (show g ∈ spanIn R {g} from Submodule.subset_span (Set.mem_singleton g))
  exact Submodule.pow_mem_pow _ hg1 M₀

theorem idealNorm_eq_iSup_of_span_eq (hP : ValuativePointProperties k) {O' : PointSpace k K} (hO : IsNormalVariety O') {J : IdealSheaf k K} {R' : Subalgebra k K}
    (hR' : R' ∈ O') {w : LocalSeminorm k K} (hc : w.IsCentredAt R') {T : Finset K} (hTne : T.Nonempty) (hTR : (T : Set K) ⊆ R')
    (hJ : J R' = spanIn R' T) : idealNorm O' J w = ⨆ f ∈ T, w.v f := by
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hO hR' hc T.finite_toSet (by simpa using hTne) hTR hJ
  apply le_antisymm
  · rw [hg]; exact le_biSup_of_mem T w.v hgT
  · refine biSup_le_of_nonneg T w.v (by rw [hg]; exact w.nonneg g) (fun f hf => hle f ?_)
    rw [hJ]; exact Submodule.subset_span hf

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts
