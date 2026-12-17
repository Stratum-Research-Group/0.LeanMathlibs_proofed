import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CentersInNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem coe_ne_zero_of_notMem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_notMem hs) (coe_ne_zero_of_notMem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_notMem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_notMem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealNormsSeparatePoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isOpenSubspace_self_of_isOpenSubspace {V W : PointSpace k K} (h : IsOpenSubspace V W) : IsOpenSubspace V V := ⟨subset_rfl, h.2⟩

theorem isOpenSubspace_spec {A : Subalgebra k K} (hA : IsNormalAffineChart A) : IsOpenSubspace (spec A) (spec A) :=
  ⟨subset_rfl, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩

theorem isCoherentIdeal_mono {V W : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) (hVW : V ⊆ W) : IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hVW)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem idealNorm_congr {W : PointSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : LocalSeminorm k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rwa [h R hR], rfl⟩

theorem isCosupportedIn_self (hi : IdealSheafProperties k) {V : PointSpace k K} {P : IdealSheaf k K} (hV : IsOpenSubspace V V) (hP : IsCoherentIdeal V P) :
    IsCosupportedIn V P P := by
  intro R hR f hf
  obtain ⟨h1, h2, -⟩ := hi.at_pt hV hP hR
  exact ⟨h1 hf, 1, by rw [pow_one, h2]; exact hf⟩

theorem idealNorm_lt_one_of_le_nonUnitsIn (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) {V : PointSpace k K} {I : IdealSheaf k K} {w : LocalSeminorm k K} {x}
    (hV : IsOpenSubspace V V) (hVv : IsNormalVariety V) (hI : IsCoherentIdeal V I) (hx : x ∈ V) (cx : w.IsCentredAt x)
    (hIx : I x ⊆ nonUnitsIn x) : idealNorm V I w < 1 := by
  obtain ⟨h1, -, T, hT, ⟨f0, hf0, -⟩, hTe⟩ := hi.at_pt hV hI hx
  have hTSubIdeal : T ⊆ I x := by rw [hTe]; exact Submodule.subset_span
  obtain ⟨⟨g, hg, e⟩, -⟩ := hp.norm hVv hx cx hT ⟨f0, hf0⟩ (hTSubIdeal.trans h1) hTe
  rw [e]
  have hg' := hIx (hTSubIdeal hg)
  exact ((cx.2 g hg'.1).2).2 hg'.2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealNormsSeparatePoints
