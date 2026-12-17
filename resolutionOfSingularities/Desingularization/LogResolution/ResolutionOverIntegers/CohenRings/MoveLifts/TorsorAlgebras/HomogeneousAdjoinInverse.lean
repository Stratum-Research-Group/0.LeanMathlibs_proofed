import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedDoubleChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousOutside
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside


open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside 

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover.mem_homogeneousPart_of_mem_piece (G : TorusGrading Λ K j) {P : Submodule Λ K} {l : Fin j → ℤ} {x : K} (h1 : x ∈ G.pc l)
    (h2 : x ∈ P) : x ∈ homogeneousPart G P :=
  (le_iSup (fun m => G.pc m ⊓ P) l) (Submodule.mem_inf.mpr ⟨h1, h2⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover.mul_mem_homogeneousPart (G : TorusGrading Λ K j) {P Q Z : Submodule Λ K}
    (h : ∀ x y, x ∈ P → y ∈ Q → x * y ∈ Z) {x y : K} (hx : x ∈ homogeneousPart G P) (hy : y ∈ homogeneousPart G Q) :
    x * y ∈ homogeneousPart G Z := by
  unfold homogeneousPart at hx hy
  refine Submodule.iSup_induction (motive := fun x => x * y ∈ homogeneousPart G Z) _ hx ?_ (by simp) ?_
  · intro l x hx
    refine Submodule.iSup_induction (motive := fun y => x * y ∈ homogeneousPart G Z) _ hy ?_ (by simp) ?_
    · intro l' y hy
      have hx' := Submodule.mem_inf.mp hx
      have hy' := Submodule.mem_inf.mp hy
      exact mem_homogeneousPart_of_mem_piece G (G.mul l l' x y hx'.1 hy'.1) (h x y hx'.2 hy'.2)
    · intro y y' h1 h2
      rw [mul_add]
      exact add_mem h1 h2
  · intro x x' h1 h2
    rw [add_mul]
    exact add_mem h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover.isHomogeneous_adjoinInverse (G : TorusGrading Λ K j) {A : Subalgebra Λ K} {h : K} (hA : G.IsHomogeneous A) (hh : ∃ l, h ∈ G.pc l) :
    G.IsHomogeneous (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A h) := by
  intro x hx
  change x ∈ homogeneousPart G _
  rw [Subalgebra.mem_toSubmodule] at hx
  have hAB : Subalgebra.toSubmodule A ≤ Subalgebra.toSubmodule (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A h) :=
    fun y hy => (le_adjoinInverse A h hy : y ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A h)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact (iSup_mono fun l => inf_le_inf_left _ hAB) (hA hx)
    · obtain ⟨l, hl⟩ := hh
      rw [Set.mem_singleton_iff.mp hx]
      exact mem_homogeneousPart_of_mem_piece G (G.inv l h hl) (inv_mem_adjoinInverse A h)
  | algebraMap r =>
    have : algebraMap Λ K r ∈ G.pc 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r G.one
    exact mem_homogeneousPart_of_mem_piece G this (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | mul x y _ _ h1 h2 => exact mul_mem_homogeneousPart G (fun x y hx hy => Subalgebra.mul_mem _ hx hy) h1 h2

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover.one_mem_spanIn_localizationAt_iff {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {x : K} (hx : x ∈ A) :
    (1 : K) ∈ spanIn (localizationAt A P) {x} ↔ (⟨x, hx⟩ : A) ∉ P := by
  constructor
  · intro h1 hxP
    obtain ⟨a, ha⟩ :=
      Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span (localizationAt A P) {x} from h1)
    rw [Subalgebra.smul_def] at ha
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at ha
    have hinv : x⁻¹ = (a : K) := by
      rw [smul_eq_mul] at ha
      exact (eq_inv_of_mul_eq_one_left ha).symm
    exact not_mem_of_inv_mem_localizationAt hP hx hx0 (hinv ▸ a.2) hxP
  · intro hxP
    have hx0 : x ≠ 0 := coe_ne_zero_of_not_mem hxP
    refine Submodule.mem_span_singleton.2 ⟨⟨x⁻¹, inv_mem_localizationAt hxP⟩, ?_⟩
    rw [Subalgebra.smul_def]
    exact inv_mul_cancel₀ hx0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover.localizationAt_mem_spec_adjoinInverse {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {h : K} (hh : h ∈ A)
    (hhP : (⟨h, hh⟩ : A) ∉ P) : localizationAt A P ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A h) := by
  refine localizationAt_mem_spec_of_le hP (le_adjoinInverse A h) (Algebra.adjoin_le ?_)
  rintro x (hx | hx)
  · exact le_localizationAt A P hx
  · rw [Set.mem_singleton_iff.1 hx]
    exact inv_mem_localizationAt hhP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover.not_mem_of_localizationAt_mem_spec_adjoinInverse {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {g : K} (hg : g ∈ A)
    (hg0 : g ≠ 0) (h : localizationAt A P ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g)) : (⟨g, hg⟩ : A) ∉ P := by
  obtain ⟨Q', -, e⟩ := h
  have : g⁻¹ ∈ localizationAt A P := by
    rw [e]
    exact Algebra.subset_adjoin (Or.inl (inv_mem_adjoinInverse A g))
  exact not_mem_of_inv_mem_localizationAt hP hg hg0 this

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover.exists_isPrime_of_quotient_ringEquiv {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {Ib : Ideal B} (κ : (A ⧸ I) ≃+* (B ⧸ Ib))
    (Pb : Ideal B) (hPb : Pb.IsPrime) (hle : Ib ≤ Pb) :
    ∃ Q : Ideal A, Q.IsPrime ∧ I ≤ Q ∧
      ∀ a b, κ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk Ib b → (a ∈ Q ↔ b ∈ Pb) := by
  have hmap : (Pb.map (Ideal.Quotient.mk Ib)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hle)
  refine ⟨(Pb.map (Ideal.Quotient.mk Ib)).comap ((κ : (A ⧸ I) →+* (B ⧸ Ib)).comp (Ideal.Quotient.mk I)),
    Ideal.comap_isPrime _ _, ?_, ?_⟩
  · intro a ha
    rw [Ideal.mem_comap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    exact zero_mem _
  · intro a b hab
    rw [Ideal.mem_comap, RingHom.comp_apply, RingEquiv.coe_toRingHom, hab]
    exact Ideal.mem_quotient_iff_mem hle

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover
