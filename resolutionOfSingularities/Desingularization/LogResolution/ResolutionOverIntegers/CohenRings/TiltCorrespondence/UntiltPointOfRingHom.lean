import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

section
variable (V : PerfectCompleteValuation p O) (L : Subalgebra Λ K) (ξ : WittVector p O) [IsDomain (UntiltRing V ξ)]
  (ε : L →+* UntiltField V ξ)

instance instIsPrimeKer : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime _

theorem isUnit_of_mem_primeCompl_ker : ∀ y : (RingHom.ker ε).primeCompl, IsUnit (ε y) := by
  intro y
  exact isUnit_iff_ne_zero.mpr (fun h => y.2 (RingHom.mem_ker.mpr h))

noncomputable def localizationKerLift : localizationAt L (RingHom.ker ε) →+* UntiltField V ξ :=
  letI := algebraLocalizationAt L (RingHom.ker ε)
  haveI := isLocalization_localizationAt L (RingHom.ker ε) inferInstance
  IsLocalization.lift (M := (RingHom.ker ε).primeCompl) (isUnit_of_mem_primeCompl_ker V L ξ ε)

theorem localizationKerLift_coe (x : L) : localizationKerLift V L ξ ε ⟨x, le_localizationAt _ _ x.2⟩ = ε x := by
  let _ := algebraLocalizationAt L (RingHom.ker ε)
  have := isLocalization_localizationAt L (RingHom.ker ε) inferInstance
  exact IsLocalization.lift_eq (M := (RingHom.ker ε).primeCompl) (isUnit_of_mem_primeCompl_ker V L ξ ε) x

theorem localizationKerLift_eq_zero_iff (x : localizationAt L (RingHom.ker ε)) :
    localizationKerLift V L ξ ε x = 0 ↔ ¬ IsUnitIn (localizationAt L (RingHom.ker ε)) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt L (RingHom.ker ε) inferInstance x x.2
  have hb0 := coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, le_localizationAt _ _ b.2⟩ = ⟨a, le_localizationAt _ _ a.2⟩ := Subtype.ext e
  have he := congrArg (localizationKerLift V L ξ ε) e'
  rw [map_mul, localizationKerLift_coe, localizationKerLift_coe] at he
  have hgb : ε b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
  have key : localizationKerLift V L ξ ε x = 0 ↔ a ∈ RingHom.ker ε := by
    rw [RingHom.mem_ker]
    constructor
    · intro h; rw [← he]; simp [h]
    · intro h
      rw [h] at he; exact (mul_eq_zero.mp he).resolve_right hgb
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

theorem localizationKerLift_algebraMap (c : Λ) :
    localizationKerLift V L ξ ε (algebraMap Λ (localizationAt L (RingHom.ker ε)) c) = ε (algebraMap Λ L c) := by
  have h1 : (algebraMap Λ (localizationAt L (RingHom.ker ε)) c) = ⟨algebraMap Λ L c, le_localizationAt _ _ (algebraMap Λ L c).2⟩ := rfl
  rw [h1, localizationKerLift_coe]

noncomputable def untiltPointOfRingHom {m : ℕ} (t : Fin m → Λ) (hd : IsDistinguished V ξ)
    (hadm : ∀ i, untiltFieldNorm V ξ (ε (algebraMap Λ L (t i))) < 1)
    (hbdd : ∀ c : Λ, untiltFieldNorm V ξ (ε (algebraMap Λ L c)) ≤ 1) : UntiltPoint V Λ K t where
  ξ := ξ
  dist := hd
  R := localizationAt L (RingHom.ker ε)
  η := localizationKerLift V L ξ ε
  ker := localizationKerLift_eq_zero_iff V L ξ ε
  adm := fun i => by rw [localizationKerLift_algebraMap]; exact hadm i
  bdd := fun c => by rw [localizationKerLift_algebraMap]; exact hbdd c

variable {m : ℕ} (t : Fin m → Λ) (hd : IsDistinguished V ξ) (hadm : ∀ i, untiltFieldNorm V ξ (ε (algebraMap Λ L (t i))) < 1)
  (hbdd : ∀ c : Λ, untiltFieldNorm V ξ (ε (algebraMap Λ L c)) ≤ 1)

theorem untiltPointOfRingHom_support : (untiltPointOfRingHom V L ξ ε t hd hadm hbdd).R = localizationAt L (RingHom.ker ε) := rfl

theorem untiltPointOfRingHom_eval (x : L) (hx : (x : K) ∈ (untiltPointOfRingHom V L ξ ε t hd hadm hbdd).R) :
    (untiltPointOfRingHom V L ξ ε t hd hadm hbdd).η ⟨x, hx⟩ = ε x := localizationKerLift_coe V L ξ ε x

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
