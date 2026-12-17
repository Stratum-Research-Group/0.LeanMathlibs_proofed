import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LocalProductDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]

section
variable (V : PerfectCompleteValuation p O) (L : Subalgebra Λ K) (ξ : WittVector p O) [IsDomain (UntiltRing V ξ)]
  (ε : L →ₐ[Λ] UntiltField V ξ)

instance instIsPrimeKer : (RingHom.ker (ε : L →+* UntiltField V ξ)).IsPrime := RingHom.ker_isPrime _

theorem isUnit_apply_primeCompl_ker : ∀ y : (RingHom.ker (ε : L →+* UntiltField V ξ)).primeCompl, IsUnit ((ε : L →+* UntiltField V ξ) y) := by
  intro y
  exact isUnit_iff_ne_zero.mpr (fun h => y.2 (RingHom.mem_ker.mpr h))

noncomputable def localizationKerLift : localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ)) →+* UntiltField V ξ :=
  letI := algebraLocalizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ))
  haveI := isLocalization_localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ)) inferInstance
  IsLocalization.lift (M := (RingHom.ker (ε : L →+* UntiltField V ξ)).primeCompl) (isUnit_apply_primeCompl_ker V L ξ ε)

theorem localizationKerLift_coe (x : L) : localizationKerLift V L ξ ε ⟨x, le_localizationAt _ _ x.2⟩ = ε x := by
  let _ := algebraLocalizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ))
  have := isLocalization_localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ)) inferInstance
  exact IsLocalization.lift_eq (M := (RingHom.ker (ε : L →+* UntiltField V ξ)).primeCompl) (isUnit_apply_primeCompl_ker V L ξ ε) x

theorem localizationKerLift_eq_zero_iff (x : localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ))) :
    localizationKerLift V L ξ ε x = 0 ↔ ¬ IsUnitIn (localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ))) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ)) inferInstance x x.2
  have hb0 := coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, le_localizationAt _ _ b.2⟩ = ⟨a, le_localizationAt _ _ a.2⟩ := Subtype.ext e
  have he := congrArg (localizationKerLift V L ξ ε) e'
  rw [map_mul, localizationKerLift_coe, localizationKerLift_coe] at he
  have hgb : ε b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
  have key : localizationKerLift V L ξ ε x = 0 ↔ a ∈ RingHom.ker (ε : L →+* UntiltField V ξ) := by
    rw [RingHom.mem_ker]
    constructor
    · intro h; show ε a = 0; rw [← he]; simp [h]
    · intro h; have h' : ε a = 0 := h
      rw [h'] at he; exact (mul_eq_zero.mp he).resolve_right hgb
  rw [key]
  constructor
  · rintro ha ⟨_, hx0, hxi⟩
    have e1 : x * ⟨(x : K)⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h3 := congrArg (localizationKerLift V L ξ ε) e1
    rw [map_mul, map_one, key.mpr ha, zero_mul] at h3
    exact zero_ne_one h3
  · intro hU
    by_contra ha
    apply hU
    have ha0 := coe_ne_zero_of_notMem ha
    have hx : (x : K) = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨x.2, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt _ _ b.2) (inv_mem_localizationAt _ _ ha)

noncomputable def localizationKerLiftAlgHom : localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ)) →ₐ[Λ] UntiltField V ξ :=
  { localizationKerLift V L ξ ε with
    commutes' := fun a => by
      have h1 : (algebraMap Λ (localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ))) a) =
          ⟨algebraMap Λ L a, le_localizationAt _ _ (algebraMap Λ L a).2⟩ := rfl
      show localizationKerLift V L ξ ε (algebraMap Λ _ a) = _
      rw [h1, localizationKerLift_coe]
      exact ε.commutes a }

noncomputable def untiltPointOfAlgHom (hd : IsDistinguished V ξ) : UntiltPoint V Λ K where
  ξ := ξ
  dist := hd
  R := localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ))
  η := localizationKerLiftAlgHom V L ξ ε
  ker := localizationKerLift_eq_zero_iff V L ξ ε

theorem untiltPointOfAlgHom_support (hd : IsDistinguished V ξ) :
    (untiltPointOfAlgHom V L ξ ε hd).R = localizationAt L (RingHom.ker (ε : L →+* UntiltField V ξ)) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
