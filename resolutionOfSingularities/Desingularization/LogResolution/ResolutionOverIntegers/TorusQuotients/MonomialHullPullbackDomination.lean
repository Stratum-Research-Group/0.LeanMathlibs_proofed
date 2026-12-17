import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ConstantOnBall
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

variable (k : Type u) [CommRing k]

theorem dominates_of_spanIn_eq_singleton (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R S Y0 : Subalgebra k K} {w : LocalSeminorm k K}
    (hR : R ∈ W) (cS : w.IsCentredAt S) (hS : IsNormal S) (hd : Dominates S R)
    (hpr : ∃ g, spanIn S (J R) = spanIn S {g}) (hY0 : Y0 ∈ normalizedBlowup W J) (cY0 : w.IsCentredAt Y0) : Dominates S Y0 := by
  obtain ⟨R'', hR''N, hd''⟩ := hN.up hW hJ hR (hP.cen_loc cS) hS hd hpr
  have hNv := (hN.var hW hJ).1
  have := hP.cen_uniq hNv hR''N hY0 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates cS hd'') cY0
  rw [← this]; exact hd''

theorem eq_of_dominates_of_isCentredAt (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {S : Subalgebra k K} {w : LocalSeminorm k K} (cS : w.IsCentredAt S) :
    ∀ R0 ∈ F.X, ∀ R0' ∈ F.X, Dominates S R0 → Dominates S R0' → R0 = R0' := by
  obtain ⟨O, hO, hOd⟩ := hP.cen_val w
  exact fun R0 h0 R0' h0' a b => eq_of_dominates_of_exists_valuationSubring F.var ⟨O, hO, hOd S cS⟩ h0 h0' a b

theorem pullback_eq_spanIn_singleton_of_dominates (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {J : IdealSheaf k K} {R S : Subalgebra k K} {w : LocalSeminorm k K} (cS : w.IsCentredAt S)
    (hRX : ∃ R0 ∈ F.X, Dominates R R0) (hd : Dominates S R) {g : K} (hpr : pullback F.X J R = spanIn R {g}) :
    pullback F.X J S = spanIn S {g} := by
  apply Set.Subset.antisymm
  · refine (pullback_subset_spanIn_pullback (eq_of_dominates_of_isCentredAt k hP cS) hd hRX).trans ?_
    rw [hpr]; exact spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le hd.1)
  · have hgS : g ∈ pullback F.X J S := pullback_subset_pullback_of_dominates hd (by rw [hpr]; exact subset_spanIn (Set.mem_singleton g))
    unfold pullback at hgS ⊢
    exact spanIn_subset_spanIn_of_subset (Set.singleton_subset_iff.2 hgS)

theorem mem_boundaryMonoid_of_pullback_eq_spanIn_singleton (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {R1 S : Subalgebra k K} (hR1 : R1 ∈ F.X) (hlS : IsLocalSubalgebra S)
    (hd : Dominates S R1) {g : K} (hg : pullback F.X J S = spanIn S {g}) : g ∈ boundaryMonoid (pullback F.X F.π) S := by
  obtain ⟨hgS, hg0⟩ := mem_and_ne_zero_of_pullback_eq_spanIn_singleton F.var hJ.1 hR1 hd hg
  have ePS : pullback F.X J S = spanIn S (J R1) := hI.pull_at F.var hR1 hlS hd
  refine ⟨hgS, hg0, ?_⟩
  rw [hI.pull_at F.var hR1 hlS hd]
  apply spanIn_subset_radical_of_subset hgS
  intro s hs
  have hs' : s ∈ pullback F.X F.π R1 := by rw [hI.pull_self F.var F.idl hR1]; exact hs
  obtain ⟨-, n, hn⟩ := hJ.2.2 R1 hR1 hs'
  refine ⟨hd.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal F.var F.idl hR1 hs), n, ?_⟩
  rw [← hg, ePS]
  exact spanIn_subset_spanIn_of_le hd.1 hn

theorem pullback_subset_monomialHullPullback (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) {K : Type u}
    [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K} {J : IdealSheaf k K}
    (hl : IsRegularInvariantOpenOfModel F I V) (hJ : F.IsAdmissibleIdeal F.X J) {R : Subalgebra k K} (hRV : R ∈ V) : pullback F.X J R ⊆ monomialHullPullback F J R := by
  obtain ⟨hW, -, -⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hl
  obtain ⟨hJi, -, hJc⟩ := hPQ K j F _ V J hW hl.2.1 hJ
  exact ((hM3 K j F _ V (pullback F.X J) hW hl.2.1 (fun R hR => (hl.2.2.2.2 R hR).1) hJi hJc).2.2.2.1 R hRV).2

theorem boundaryMonoid_subset_of_dominates {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {R S : Subalgebra k K} {w : LocalSeminorm k K} (cS : w.IsCentredAt S) (hd : Dominates S R)
    (hRX : ∃ R0 ∈ F.X, Dominates R R0) : boundaryMonoid (pullback F.X F.π) R ⊆ boundaryMonoid (pullback F.X F.π) S := by
  intro n hn
  obtain ⟨hnR, hn0, hrad⟩ := hn
  exact ⟨hd.1 hnR, hn0, (pullback_subset_spanIn_pullback (eq_of_dominates_of_isCentredAt k hP cS) hd hRX).trans
    (spanIn_subset_radical_of_subset (hd.1 hnR) fun x hx => mem_radical_of_le hd.1 (hrad hx))⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
