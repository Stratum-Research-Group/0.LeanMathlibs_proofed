import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerBaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealNormPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_refl _, subset_refl _⟩

theorem isOpenSubspace_trans {A B C : PointSpace k K} (hAB : IsOpenSubspace A B) (hBC : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨le_trans hAB.1 hBC.1, hAB.2⟩

theorem one_mem_pullback_top {X : PointSpace k K} (hX : IsNormalVariety X) {I : IdealSheaf k K} (hI : IsCoherentIdeal X I)
    (htop : (⊤ : Subalgebra k K) ∈ X) : (1 : K) ∈ pullback X I ⊤ := by
  obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isCoherentIdeal hX hI htop
  have hfp : f ∈ Submodule.span (⊤ : Subalgebra k K) {g | ∃ R ∈ X, Dominates ⊤ R ∧ g ∈ I R} :=
    Submodule.subset_span ⟨⊤, htop, dominates_refl _, hf⟩
  have e : (1 : K) = (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) • f := by
    simp [Subalgebra.smul_def, hf0]
  show (1 : K) ∈ Submodule.span (⊤ : Subalgebra k K) {g | ∃ R ∈ X, Dominates ⊤ R ∧ g ∈ I R}
  rw [e]; exact Submodule.smul_mem _ _ hfp

theorem isPrincipalAt_of_one_mem {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) {R : Subalgebra k K}
    (hR : R ∈ W) (h1 : (1 : K) ∈ I R) : IsPrincipalAt I R :=
  ⟨1, by rw [eq_of_one_mem_of_isCoherentIdeal hW hI hR h1, spanIn_eq_of_one_mem (Set.singleton_subset_iff.2 R.one_mem)
    (subset_spanIn (Set.mem_singleton 1))]⟩

theorem mem_radicalIn_mul {R : Subalgebra k K} {a b h : K} (ha : h ∈ radicalIn R {a}) (hb : h ∈ radicalIn R {b}) :
    h ∈ radicalIn R {a * b} := by
  obtain ⟨hR, n, hn⟩ := ha
  obtain ⟨-, m, hm⟩ := hb
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show h ^ n ∈ Submodule.span R {a} from hn)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (show h ^ m ∈ Submodule.span R {b} from hm)
  refine ⟨hR, n + m, Submodule.mem_span_singleton.2 ⟨r * s, ?_⟩⟩
  simp only [Subalgebra.smul_def, smul_eq_mul] at hr hs ⊢
  rw [pow_add, ← hr, ← hs]; push_cast; ring

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ boundaryMonoid π R) (hb : b ∈ boundaryMonoid π R) :
    a * b ∈ boundaryMonoid π R :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun _ hh => mem_radicalIn_mul (ha.2.2 hh) (hb.2.2 hh)⟩

theorem pow_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {a : K} (ha : a ∈ boundaryMonoid π R) (n : ℕ) : a ^ n ∈ boundaryMonoid π R := by
  induction n with
  | zero =>
    refine ⟨by rw [pow_zero]; exact R.one_mem, by simp, fun h hh => ⟨(ha.2.2 hh).1, 0, ?_⟩⟩
    rw [pow_zero, pow_zero]; exact subset_spanIn (Set.mem_singleton 1)
  | succ n ih => rw [pow_succ]; exact mul_mem_boundaryMonoid ih ha

theorem mem_boundaryMonoid_of_eq_spanIn_singleton {W : PointSpace k K} (hW : IsNormalVariety W) {I π : IdealSheaf k K} (hI : IsCoherentIdeal W I) (hc : IsCosupportedIn W I π)
    {R : Subalgebra k K} (hR : R ∈ W) {g : K} (hg : I R = spanIn R {g}) : g ∈ boundaryMonoid π R := by
  have hgI : g ∈ I R := hg ▸ subset_spanIn (Set.mem_singleton g)
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hW hI hR hgI, ?_, ?_⟩
  · rintro rfl
    obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isCoherentIdeal hW hI hR
    rw [hg] at hf; unfold spanIn at hf; simp at hf; exact hf0 hf
  · intro h hh
    obtain ⟨hhR, n, hn⟩ := hc R hR hh
    exact ⟨hhR, n, by rw [hg, spanIn_spanIn] at hn; exact hn⟩

open Classical in
theorem exists_finset_boundaryMonoid_generators_of_isMonomialIdealAt {π m : IdealSheaf k K} {R : Subalgebra k K} (hmono : IsMonomialIdealAt π m R) {S : Set K}
    (hSf : S.Finite) (hS : m R = spanIn R S) :
    ∃ T : Finset K, (↑T : Set K) ⊆ m R ∩ boundaryMonoid π R ∧ m R = spanIn R ↑T := by
  have hsub : ∀ x ∈ S, ∃ T : Finset K, (↑T : Set K) ⊆ m R ∩ boundaryMonoid π R ∧ x ∈ Submodule.span R (↑T : Set K) := by
    intro x hx
    have h1 : x ∈ m R := hS ▸ subset_spanIn hx
    rw [hmono] at h1
    exact Submodule.mem_span_finite_of_mem_span h1
  choose! T hT hxT using hsub
  have hmm : spanIn R (m R) = m R := by rw [hS, spanIn_spanIn]
  refine ⟨hSf.toFinset.biUnion T, ?_, ?_⟩
  · rw [Finset.coe_biUnion]
    exact Set.iUnion₂_subset fun x hx => hT x (hSf.mem_toFinset.1 hx)
  · apply Set.Subset.antisymm
    · rw [hS]
      apply spanIn_subset_spanIn_of_subset
      intro x hx
      refine spanIn_mono ?_ (hxT x hx)
      exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (hSf.mem_toFinset.2 hx))
    · have : (↑(hSf.toFinset.biUnion T) : Set K) ⊆ m R := by
        rw [Finset.coe_biUnion]
        exact Set.iUnion₂_subset fun x hx => fun y hy => (hT x (hSf.mem_toFinset.1 hx) hy).1
      exact le_trans (spanIn_mono this) hmm.le

theorem span_singleton_pow_le (R : Subalgebra k K) (g : K) (n : ℕ) :
    (Submodule.span R {g}) ^ n ≤ Submodule.span R {g ^ n} := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc _ ≤ Submodule.span R {g ^ n} * Submodule.span R {g} := mul_le_mul' ih le_rfl
      _ = _ := by rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

open Classical in
theorem idealMul_idealPow_eq_spanIn_pow_mul {P m : IdealSheaf k K} {R : Subalgebra k K} {g : K} (hP : P R = spanIn R {g}) {T : Finset K}
    (hT : m R = spanIn R ↑T) (hTm : (↑T : Set K) ⊆ m R) (d : ℕ) :
    idealMul (idealPow P d) m R ⊆ spanIn R ↑(T.image (fun t => g ^ d * t)) ∧
    (↑(T.image (fun t => g ^ d * t)) : Set K) ⊆ idealMul (idealPow P d) m R := by
  have hspan : Submodule.span R (P R) = Submodule.span R {g} := by
    rw [hP]; unfold spanIn; exact Submodule.span_eq _
  have hgs : g ∈ Submodule.span R (P R) := hspan ▸ Submodule.subset_span (Set.mem_singleton g)
  have key : ∀ b ∈ Submodule.span R (↑T : Set K),
      g ^ d * b ∈ Submodule.span R (↑(T.image (fun t => g ^ d * t)) : Set K) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by rw [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  constructor
  · unfold idealMul
    apply spanIn_subset_spanIn_of_subset
    rintro f ⟨a, ha, b, hb, rfl⟩
    have ha1 : a ∈ (Submodule.span R (P R)) ^ d := ha
    rw [hspan] at ha1
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (span_singleton_pow_le R g d ha1)
    rw [hT] at hb
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r (key b hb)
  · intro f hf
    rw [Finset.coe_image] at hf
    obtain ⟨t, ht, rfl⟩ := hf
    exact subset_spanIn ⟨g ^ d, Submodule.pow_mem_pow _ hgs d, t, hTm ht, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
