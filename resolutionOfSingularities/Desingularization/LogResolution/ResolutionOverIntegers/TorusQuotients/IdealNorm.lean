import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelBasic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Submodule
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_idealNorm_eq_seminorm_and_le (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R₀ : Subalgebra k K} (h0 : R₀ ∈ X) {w : LocalSeminorm k K} (c0 : w.IsCentredAt R₀) :
    J R₀ ⊆ R₀ ∧ (∃ g ∈ J R₀, idealNorm X J w = w.v g) ∧ ∀ f ∈ J R₀, w.v f ≤ idealNorm X J w := by
  obtain ⟨T, tf, tR, ⟨f, hf, -⟩, e⟩ := exists_finite_generators (isOpenSubspace_self hX) hJ h0
  obtain ⟨⟨g, hg, eg⟩, hb⟩ := hP.norm hX h0 c0 tf ⟨f, hf⟩ tR e
  refine ⟨ideal_subset (isOpenSubspace_self hX) hJ h0, ⟨g, ?_, eg⟩, hb⟩
  rw [e]
  exact subset_span hg

theorem idealNorm_nonneg (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R₀ : Subalgebra k K} (h0 : R₀ ∈ X) {w : LocalSeminorm k K} (c0 : w.IsCentredAt R₀) : 0 ≤ idealNorm X J w := by
  obtain ⟨-, ⟨g, -, eg⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP hX hJ h0 c0
  rw [eg]
  exact w.nonneg g

theorem idealNorm_le_of_span_le (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J J' : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    (hJ' : IsCoherentIdeal X J') {R₀ R : Subalgebra k K} (h0 : R₀ ∈ X) (le : R₀ ≤ R) {w : LocalSeminorm k K} (c0 : w.IsCentredAt R₀)
    (c : w.IsCentredAt R) (e : span R (J R₀) ≤ span R (J' R₀)) : idealNorm X J w ≤ idealNorm X J' w := by
  obtain ⟨-, ⟨g, hg, eg⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP hX hJ h0 c0
  obtain ⟨s', -, b'⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP hX hJ' h0 c0
  rw [eg]
  exact (toFun_le_of_mem_span c (fun x hx => le (s' hx)) (idealNorm_nonneg hIs hP hX hJ' h0 c0) b' g (e (subset_span hg))).2

theorem idealNorm_eq_of_span_eq (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J J' : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    (hJ' : IsCoherentIdeal X J') {R₀ R : Subalgebra k K} (h0 : R₀ ∈ X) (le : R₀ ≤ R) {w : LocalSeminorm k K} (c0 : w.IsCentredAt R₀)
    (c : w.IsCentredAt R) (e : span R (J R₀) = span R (J' R₀)) : idealNorm X J w = idealNorm X J' w :=
  le_antisymm (idealNorm_le_of_span_le hIs hP hX hJ hJ' h0 le c0 c e.le) (idealNorm_le_of_span_le hIs hP hX hJ' hJ h0 le c0 c e.ge)

theorem below (hP : ValuativePointProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {I : IdealSheaf k K} {R R₀ : Subalgebra k K} {w : LocalSeminorm k K}
    (hR : R ∈ normalizedBlowup X I) (c : w.IsCentredAt R) (h0 : R₀ ∈ X) (c0 : w.IsCentredAt R₀) : Dominates R R₀ := by
  obtain ⟨R₁, h1, -, -, -, -, -, -, d⟩ := hR
  obtain rfl := hP.cen_uniq hX h1 h0 (isCentredAt_of_dominates c d) c0
  exact d

theorem isSeenMonomiallyAt_congr {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I J J' : IdealSheaf k K} {w : LocalSeminorm k K} (h : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F I J w)
    (e : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F I, w.IsCentredAt R → pullback F.X J R = pullback F.X J' R)
    (n : idealNorm F.X J w = idealNorm F.X J' w) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F I J' w := by
  obtain ⟨R, hR, c, T, hT, hs, hv⟩ := h
  exact ⟨R, hR, c, T, hT, e R hR c ▸ hs, fun m hm => n ▸ hv m hm⟩

theorem mem_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {A : Set K} {x : K} (hx : x ∈ spanIn R A) : x ∈ spanIn S A := by
  show x ∈ span S A
  rw [← span_span_of_le h A]
  exact subset_span hx

theorem isSeenMonomiallyAt_of_le (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I I' J : IdealSheaf k K}
    (hI : IsCoherentIdeal F.X I) {w : LocalSeminorm k K} {R₀ R R₁ : Subalgebra k K} (h0 : R₀ ∈ F.X) (c0 : w.IsCentredAt R₀)
    (hR : R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F I) (c : w.IsCentredAt R) (hR₁ : R₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F I') (c₁ : w.IsCentredAt R₁)
    (le : R ≤ R₁) (h : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F I J w) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F I' J w := by
  obtain ⟨R', hR', c', T, hT, hs, hv⟩ := h
  obtain rfl := hP.cen_uniq (hN.var F.var hI).1 hR'.1 hR.1 c' c
  have d := below hP F.var hR'.1 c' h0 c0
  have d₁ : Dominates R₁ R₀ := dominates_of_isCentredAt_of_le c0 c₁ (d.1.trans le)
  have pa : ∀ J : IdealSheaf k K, pullback F.X J R' = spanIn R' (J R₀) := fun J => hIs.pull_at F.var h0 (hP.cen_loc c') d
  have pa₁ : ∀ J : IdealSheaf k K, pullback F.X J R₁ = spanIn R₁ (J R₀) := fun J =>
    hIs.pull_at F.var h0 (hP.cen_loc c₁) d₁
  refine ⟨R₁, hR₁, c₁, T, fun m hm => ?_, ?_, hv⟩
  · have hm' := hT hm
    refine ⟨le hm'.1, hm'.2.1, ?_⟩
    rw [pa₁]
    refine PrincipalAtCenter.spanIn_subset_radical_of_subset (le hm'.1) fun f hf => PrincipalAtCenter.mem_radical_of_le le (hm'.2.2 ?_)
    rw [pa]
    exact subset_span hf
  · rw [pa₁]
    have key : J R₀ ⊆ (span R₁ (T : Set K) : Set K) := fun f hf => by
      have h1 : f ∈ spanIn R' (T : Set K) := hs (by rw [pa]; exact subset_span hf)
      exact mem_spanIn_of_le le h1
    exact fun x hx => span_le.2 key hx
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_of_seminorm_mul_maximal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {B r : IdealSheaf k K} (hBi : IsCoherentIdeal X B) (hri : IsCoherentIdeal X r) {w : LocalSeminorm k K} {R₀ R R₁ : Subalgebra k K} (h0 : R₀ ∈ X)
    (c0 : w.IsCentredAt R₀) (hR : R ∈ normalizedBlowup X B) (c : w.IsCentredAt R) (hR₁ : R₁ ∈ normalizedBlowup X r) (c₁ : w.IsCentredAt R₁)
    {b c' : K} (hb : b ∈ B R₀) (hcR : c' ∈ R₀) (hsub : ∀ f ∈ B R₀, f * c' ∈ r R₀)
    (hpos : 0 < w.v (b * c')) (hmax : ∀ f ∈ r R₀, w.v f ≤ w.v (b * c')) : R ≤ R₁ := by
  have hu : ∀ R'' ∈ X, w.IsCentredAt R'' → R'' = R₀ := fun R'' h c'' => hP.cen_uniq hX h h0 c'' c0
  have d₁ := below hP hX hR₁ c₁ h0 c0
  have l₁ := hP.cen_loc c₁
  have hn₁ : IsNormal R₁ := (hB.pt (isChartPoint_of_isNormalVariety (hN.var hX hri).1 hR₁)).2.1
  obtain ⟨h, eh⟩ := (hN.var hX hri).2.2.1 R₁ hR₁
  rw [hIs.pull_at hX h0 l₁ d₁] at eh
  have sh : span R₁ (r R₀) = span R₁ {h} := SetLike.coe_injective eh
  have rsub := ideal_subset (isOpenSubspace_self hX) hri h0
  have hh : h ∈ span R₁ (r R₀) := by
    rw [sh]
    exact mem_span_singleton_self h
  have hv := toFun_le_of_mem_span c₁ (fun x hx => d₁.1 (rsub hx)) (w.nonneg _) hmax h hh
  have bc : b * c' ∈ r R₀ := hsub b hb
  have e := span_singleton_eq_of_toFun_le c₁ sh hv.1 (subset_span bc) hpos hv.2
  have bR := ideal_subset (isOpenSubspace_self hX) hBi h0 hb
  have vb : 0 < w.v b := by
    have hm := w.mul b (c0.1 bR) c' (c0.1 hcR)
    rw [hm] at hpos
    rcases (w.nonneg b).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
  have c0' : c' ≠ 0 := by
    rintro rfl
    rw [mul_zero, toFun_zero_of_isCentredAt c0] at hpos
    exact lt_irrefl 0 hpos
  refine le_of_mem_normalizedBlowup_of_isCentredAt hu hR c c₁ d₁.1 hn₁ (ideal_subset (isOpenSubspace_self hX) hBi h0) hb vb (g := b) ?_
  apply le_antisymm _ (span_mono (Set.singleton_subset_iff.2 hb))
  rw [span_le]
  intro f hf
  have hfc : f * c' ∈ span R₁ {b * c'} := by
    rw [← e]
    exact subset_span (hsub f hf)
  obtain ⟨s, hs⟩ := mem_span_singleton.1 hfc
  refine mem_span_singleton.2 ⟨s, ?_⟩
  have e2 : (s : K) * (b * c') = f * c' := hs
  show (s : K) * b = f
  apply mul_right_cancel₀ c0'
  rw [mul_assoc, e2]

theorem le_of_isNormal_of_span_eq_singleton (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {r : IdealSheaf k K} (hri : IsCoherentIdeal X r)
    {w : LocalSeminorm k K} {R₀ S R₁ : Subalgebra k K} (h0 : R₀ ∈ X) (c0 : w.IsCentredAt R₀) (hR₁ : R₁ ∈ normalizedBlowup X r)
    (c₁ : w.IsCentredAt R₁) (cS : w.IsCentredAt S) (le : R₀ ≤ S) (hn : IsNormal S) {f : K} (hf : f ∈ r R₀)
    (hp : 0 < w.v f) {g : K} (hg : span S (r R₀) = span S {g}) : R₁ ≤ S :=
  le_of_mem_normalizedBlowup_of_isCentredAt (fun R'' h c'' => hP.cen_uniq hX h h0 c'' c0) hR₁ c₁ cS le hn (ideal_subset (isOpenSubspace_self hX) hri h0) hf hp hg
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
