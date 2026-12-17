import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereGermDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem dominates_trans {R2 R1 R0 : Subalgebra k K} (h1 : Dominates R2 R1) (h0 : Dominates R1 R0) : Dominates R2 R0 :=
  ⟨le_trans h0.1 h1.1, fun _ hf => h1.2 (h0.2 hf)⟩

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R1 R0 : Subalgebra k K} (hw : w.IsCentredAt R1) (hd : Dominates R1 R0) :
    w.IsCentredAt R0 := by
  refine ⟨le_trans hd.1 hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn hu
    exact (hd.2 ⟨hf, hn⟩).2 hu

theorem spanIn_eq_of_one_mem {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) (h1 : (1 : K) ∈ spanIn R S) :
    spanIn R S = (R : Set K) := by
  ext x
  constructor
  · intro hx
    unfold spanIn at hx
    refine Submodule.span_induction (p := fun x _ => x ∈ (R : Set K)) (fun y hy => hS hy) ?_ ?_ ?_ hx
    · exact R.zero_mem
    · intro a b _ _ ha hb
      exact R.add_mem ha hb
    · intro a b _ hb
      simpa [Algebra.smul_def] using R.mul_mem a.2 hb
  · intro hx
    have h2 : (⟨x, hx⟩ : R) • (1 : K) ∈ Submodule.span R S := Submodule.smul_mem _ _ h1
    have e : (⟨x, hx⟩ : R) • (1 : K) = x := by simp [Subalgebra.smul_def]
    rw [e] at h2
    exact h2

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ (R : Set K) := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ (R : Set K)) (fun y hy => hS hy) ?_ ?_ ?_ hx
  · exact R.zero_mem
  · intro a b _ _ ha hb
    exact R.add_mem ha hb
  · intro a b _ hb
    simpa [Algebra.smul_def] using R.mul_mem a.2 hb

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

theorem spanIn_spanIn {R : Subalgebra k K} {S : Set K} : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  simp

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  have h2 := spanIn_mono (R := R) h
  rwa [spanIn_spanIn] at h2

theorem spanIn_subset_spanIn_of_le {R R1 : Subalgebra k K} (hle : R ≤ R1) {S : Set K} : spanIn R S ⊆ spanIn R1 S := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ spanIn R1 S) (fun y hy => subset_spanIn hy) ?_ ?_ ?_ hx
  · exact (Submodule.span R1 S).zero_mem
  · intro a b _ _ ha hb
    exact (Submodule.span R1 S).add_mem ha hb
  · intro a b _ hb
    have h2 : (⟨(a : K), hle a.2⟩ : R1) • b ∈ Submodule.span R1 S := Submodule.smul_mem _ _ hb
    have e : (⟨(a : K), hle a.2⟩ : R1) • b = a • b := by simp [Subalgebra.smul_def]
    rw [e] at h2
    exact h2

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem exists_isNormalAffineChart_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, _, _, hs, rfl⟩, _⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, fun R' h' => Set.mem_biUnion hA h'⟩

theorem isOpenSubspace_self {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨le_refl _, fun _ hR => exists_isNormalAffineChart_of_mem hW hR⟩

theorem exists_finite_spanIn_eq_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) {R : Subalgebra k K}
    (hR : R ∈ W) : ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ I R = spanIn R S := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem hW hR
  obtain ⟨S, hSf, hSA, hne, hS⟩ := hI A hA hAW
  exact ⟨S, hSf, fun x hx => le_of_mem_spec hRA (hSA hx), hne, hS R hRA⟩

theorem subset_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) {R : Subalgebra k K}
    (hR : R ∈ W) : I R ⊆ (R : Set K) := by
  obtain ⟨S, _, hSR, _, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hI hR
  rw [hS]
  exact spanIn_subset_of_subset hSR

theorem exists_mem_ne_zero_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) {R : Subalgebra k K}
    (hR : R ∈ W) : ∃ f ∈ I R, f ≠ 0 := by
  obtain ⟨S, _, _, ⟨f, hf, hf0⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hI hR
  exact ⟨f, hS ▸ subset_spanIn hf, hf0⟩

theorem spanIn_eq_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) {R : Subalgebra k K}
    (hR : R ∈ W) : spanIn R (I R) = I R := by
  obtain ⟨S, _, _, _, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hI hR
  rw [hS, spanIn_spanIn]

theorem eq_of_one_mem_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) {R : Subalgebra k K}
    (hR : R ∈ W) (h1 : (1 : K) ∈ I R) : I R = (R : Set K) := by
  obtain ⟨S, _, hSR, _, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hI hR
  rw [hS] at h1 ⊢
  exact spanIn_eq_of_one_mem hSR h1

theorem isMonomialIdealAt_self {P : IdealSheaf k K} {R : Subalgebra k K} (hsub : P R ⊆ (R : Set K)) (hne : ∃ f ∈ P R, f ≠ 0)
    {g : K} (hg : P R = spanIn R {g}) : IsMonomialIdealAt P P R := by
  have hgP : g ∈ P R := hg ▸ subset_spanIn (Set.mem_singleton g)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := hne
    rw [hg] at hf
    unfold spanIn at hf
    simp at hf
    exact hf0 hf
  have hgM : g ∈ boundaryMonoid P R := by
    refine ⟨hsub hgP, hg0, fun f hf => ⟨hsub hf, 1, ?_⟩⟩
    rw [pow_one]
    rw [hg] at hf
    exact hf
  unfold IsMonomialIdealAt
  apply Set.Subset.antisymm
  · rw [hg]
    exact spanIn_mono (Set.singleton_subset_iff.2 ⟨hg ▸ subset_spanIn (Set.mem_singleton g), hgM⟩)
  · have h2 : spanIn R (P R ∩ boundaryMonoid P R) ⊆ spanIn R (P R) := spanIn_mono Set.inter_subset_left
    rw [hg, spanIn_spanIn] at h2
    rw [hg]
    exact h2

theorem radicalIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : radicalIn R S ⊆ radicalIn R T :=
  fun _ ⟨hf, n, hn⟩ => ⟨hf, n, spanIn_mono h hn⟩

theorem isCosupportedIn_of_isMonomialIdealAt {W : PointSpace k K} (hW : IsNormalVariety W) {π m : IdealSheaf k K} (hm : IsCoherentIdeal W m)
    (hmono : ∀ R ∈ W, IsMonomialIdealAt π m R) : IsCosupportedIn W m π := by
  intro R hR
  obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isCoherentIdeal hW hm hR
  by_cases he : m R ∩ boundaryMonoid π R = ∅
  · exfalso
    have h2 := hmono R hR
    unfold IsMonomialIdealAt at h2
    rw [he] at h2
    rw [h2] at hf
    unfold spanIn at hf
    simp at hf
    exact hf0 hf
  · obtain ⟨h, hm1, hm2⟩ := Set.nonempty_iff_ne_empty.2 he
    exact le_trans hm2.2.2 (radicalIn_mono (Set.singleton_subset_iff.2 hm1))

theorem eq_of_dominates_of_exists_valuationSubring {X : PointSpace k K} (hX : IsNormalVariety X) {R1 : Subalgebra k K}
    (hO : ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Dominates O R1)
    {R0 R0' : Subalgebra k K} (h0 : R0 ∈ X) (h0' : R0' ∈ X) (hd : Dominates R1 R0) (hd' : Dominates R1 R0') :
    R0 = R0' := by
  obtain ⟨O, hv, hOR⟩ := hO
  exact hX.2 R0 h0 R0' h0' O hv (dominates_trans hOR hd) (dominates_trans hOR hd')

theorem pullback_subset_pullback_of_dominates {X : PointSpace k K} {I : IdealSheaf k K} {R1 R : Subalgebra k K} (hd : Dominates R1 R) :
    pullback X I R ⊆ pullback X I R1 := by
  unfold pullback
  refine le_trans (spanIn_subset_spanIn_of_le hd.1) (spanIn_mono ?_)
  rintro f ⟨R0, h0, hd0, hf⟩
  exact ⟨R0, h0, dominates_trans hd hd0, hf⟩

theorem pullback_subset_spanIn_pullback {X : PointSpace k K} {I : IdealSheaf k K} {R1 R : Subalgebra k K}
    (hsep : ∀ R0 ∈ X, ∀ R0' ∈ X, Dominates R1 R0 → Dominates R1 R0' → R0 = R0')
    (hd : Dominates R1 R) (hRX : ∃ R0 ∈ X, Dominates R R0) :
    pullback X I R1 ⊆ spanIn R1 (pullback X I R) := by
  obtain ⟨R0', h0', hd0'⟩ := hRX
  unfold pullback
  apply spanIn_subset_spanIn_of_subset
  rintro f ⟨R0, h0, hd0, hf⟩
  have h2 := hsep R0 h0 R0' h0' hd0 (dominates_trans hd hd0')
  subst h2
  exact subset_spanIn (subset_spanIn ⟨R0, h0, hd0', hf⟩)

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
