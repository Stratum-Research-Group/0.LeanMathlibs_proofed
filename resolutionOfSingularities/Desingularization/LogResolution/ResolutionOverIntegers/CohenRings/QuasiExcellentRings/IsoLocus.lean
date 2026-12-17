import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ConductorPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

theorem exists_pow_map_subset_range_of_finite {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] (φ : A →+* B)
    (hφ : φ.Finite) (I : Ideal A)
    (hloc : ∀ p : Ideal A, p.IsPrime → ¬ I ≤ p → ∀ b : B, ∃ t ∉ p, ∃ a : A, φ t * b = φ a) :
    ∃ s : ℕ, ∀ y ∈ (I.map φ) ^ s, ∃ x : A, φ x = y := by
  classical
  let _ := φ.toAlgebra
  have : Module.Finite A B := hφ
  let N : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  have hsupp : ∀ p : PrimeSpectrum A, p ∈ Module.support A (B ⧸ N) → I ≤ p.asIdeal := by
    intro p hp
    by_contra h
    refine absurd hp ?_
    rw [Module.notMem_support_iff']
    intro m
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N m
    obtain ⟨t, ht, a, hab⟩ := hloc p.asIdeal p.2 h b
    refine ⟨t, ht, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, show φ a = φ t * b from hab.symm⟩
  have hrad : I ≤ (Module.annihilator A (B ⧸ N)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro p ⟨hp, hpp⟩
    apply hsupp ⟨p, hpp⟩
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]
    exact hp
  obtain ⟨s, hs⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian I)
  refine ⟨s, fun y hy => ?_⟩
  rw [← Ideal.map_pow] at hy
  have key : ∀ z ∈ (I ^ s).map φ, ∀ c : B, c * z ∈ N := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩ c
      have ha' := Module.mem_annihilator.1 (hs ha) (Submodule.Quotient.mk c)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha'
      have e : c * φ a = a • c := by rw [mul_comm]; rfl
      rw [e]; exact ha'
    · intro c; simp
    · intro x z _ _ hx hz c; rw [mul_add]; exact N.add_mem (hx c) (hz c)
    · intro d x _ hx c; rw [smul_eq_mul, ← mul_assoc]; exact hx (c * d)
  obtain ⟨x, hx⟩ := key y hy 1
  refine ⟨x, ?_⟩
  have hx' : algebraMap A B x = 1 * y := hx
  rw [one_mul] at hx'
  exact hx'

variable {Y N : Scheme.{u}} (q : N ⟶ Y)

def isoLocus : Set Y := {y | ∃ U : Y.Opens, y ∈ U ∧ IsIso (q ∣_ U)}

theorem isOpen_isoLocus : IsOpen (isoLocus q) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨U, hy, hU⟩ => ⟨U, fun _ hz => ⟨U, hz, hU⟩, U.2, hy⟩

def nonIsoLocus : TopologicalSpace.Closeds Y := ⟨(isoLocus q)ᶜ, (isOpen_isoLocus q).isClosed_compl⟩

noncomputable def nonIsoLocusIdeal : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (nonIsoLocus q)

theorem coe_support_nonIsoLocusIdeal : ((nonIsoLocusIdeal q).support : Set Y) = (isoLocus q)ᶜ := by
  rw [nonIsoLocusIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem isIso_app_of_le (W : Y.Opens) [IsIso (q ∣_ W)] (V : Y.Opens) (hV : V ≤ W) :
    IsIso (q.app V) := by
  have h1 : IsIso (q.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ V)) ≫
      N.presheaf.map (eqToHom (image_morphismRestrict_preimage q W (W.ι ⁻¹ᵁ V))).op) := by
    have h := (inferInstance : IsIso ((q ∣_ W).app (W.ι ⁻¹ᵁ V)))
    rw [morphismRestrict_app] at h
    exact h
  have h2 : IsIso (q.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ V))) := (isIso_comp_right_iff _ _).1 h1
  have e : W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hV
  rw [e] at h2
  exact h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization
