import Mathlib
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart

namespace Foliation.Curves.GaloisCharts

open IsLocalRing

theorem flat_and_map_maximalIdeal_of_etale_localizations {Af Bf S R : Type*} [CommRing Af] [CommRing Bf] [CommRing S] [CommRing R]
    [Algebra Af Bf] [Algebra.Etale Af Bf] [Algebra Af S] [Algebra Af R] [Algebra Bf R] [Algebra S R]
    [IsScalarTower Af S R] [IsScalarTower Af Bf R]
    (p : Submonoid Af) [IsLocalization p S] (M : Submonoid Bf) [IsLocalization M R]
    [IsLocalRing S] [IsLocalRing R] [IsLocalHom (algebraMap S R)] :
    Module.Flat S R ∧ (maximalIdeal S).map (algebraMap S R) = maximalIdeal R := by
  have : Algebra.Smooth Af Bf := (Algebra.Etale.iff_formallyUnramified_and_smooth.mp ‹_›).2
  have : Module.Flat Bf R := IsLocalization.flat R M
  have : Module.Flat Af R := Module.Flat.trans Af Bf R
  have : Module.Flat S R := (Module.flat_iff_of_isLocalization S p R).mpr inferInstance
  have : Algebra.FormallyUnramified Bf R := .of_isLocalization M
  have : Algebra.FormallyUnramified Af R := .comp Af Bf R
  have : Algebra.FormallyUnramified S R := .of_restrictScalars Af S R
  have : Algebra.EssFiniteType Bf R := .of_isLocalization R M
  have : Algebra.EssFiniteType Af R := .comp Af Bf R
  have : Algebra.EssFiniteType S R := .of_comp Af S R
  exact ⟨inferInstance, Algebra.FormallyUnramified.map_maximalIdeal⟩

theorem isGood_of_flat_map_maximalIdeal {k S R : Type*} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
    [IsLocalRing S] [IsLocalRing R] [Algebra S R] [IsLocalHom (algebraMap S R)] [Module.Flat S R]
    (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R)
    (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s))
    (h : Statement.RankOne.IsLogCanonical k VS) : Statement.RankOne.IsLogCanonical k V := by
  rw [Local.Uniformization.isGood_iff_derivationLinearPart] at h ⊢
  by_cases hV : ∀ r, V r ∈ maximalIdeal R
  · have hVS : ∀ s, VS s ∈ maximalIdeal S := Local.Uniformization.derivation_mem_maximalIdeal_of_comp V VS hcomp hV
    right
    refine ⟨hV, ?_⟩
    rw [Local.Uniformization.isNilpotent_derivationLinearPart_iff_of_flat hm V VS hcomp hV hVS]
    rcases h with ⟨s, hs⟩ | ⟨_, hn⟩
    · exact absurd (hVS s) hs
    · exact hn
  · push Not at hV
    exact Or.inl hV

section Der

variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [AddCommGroup M] [Module T M] [Module S M] [Module R M]
  [IsScalarTower S T M] [IsScalarTower R T M] [IsScalarTower R S M]

theorem derivation_extend_of_formallyEtale [Algebra.FormallyEtale S T] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  let L₀ : KaehlerDifferential R S →ₗ[S] M := D.liftKaehlerDifferential
  let L₁ : TensorProduct S T (KaehlerDifferential R S) →ₗ[T] M := L₀.liftBaseChange T
  let L₂ : KaehlerDifferential R T →ₗ[T] M := L₁ ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
  refine ⟨L₂.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  simp [L₂, L₁, L₀, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem derivation_ext_of_formallyUnramified [Algebra.FormallyUnramified S T] (D₁ D₂ : Derivation R T M)
    (h : ∀ s, D₁ (algebraMap S T s) = D₂ (algebraMap S T s)) : D₁ = D₂ := by
  let E := D₁ - D₂
  have hE : ∀ s, E (algebraMap S T s) = 0 := fun s => by simp [E, h]
  let E' : Derivation S T M :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun s t => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, E.leibniz, hE, smul_zero, add_zero, algebraMap_smul]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  have h0 : E'.liftKaehlerDifferential = 0 :=
    LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  ext t
  have h1 := E'.liftKaehlerDifferential_comp_D t
  rw [h0] at h1
  have h2 : E t = 0 := (by simpa using h1.symm : E' t = 0)
  exact sub_eq_zero.mp h2

end Der

theorem derivation_mem_range_of_formallyEtale {k S R M : Type*} [CommRing k] [CommRing S] [CommRing R] [CommRing M]
    [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R] [Algebra R M] [Algebra S M] [Algebra k M]
    [IsScalarTower S R M] [IsScalarTower k R M] [IsScalarTower k S M] [Algebra.FormallyEtale S R]
    (VS : Derivation k S S) (W : Derivation k R M)
    (hW : ∀ s, W (algebraMap S R s) = algebraMap S M (VS s)) :
    ∃ V : Derivation k R R, ∀ r, W r = algebraMap R M (V r) := by
  obtain ⟨V, hV⟩ := derivation_extend_of_formallyEtale (R := k) (S := S) (T := R) (M := R) ((Algebra.linearMap S R).compDer VS)
  refine ⟨V, fun r => ?_⟩
  have h := derivation_ext_of_formallyUnramified (R := k) (S := S) (T := R) (M := M) W ((Algebra.linearMap R M).compDer V)
    (fun s => by
      rw [hW]
      change _ = algebraMap R M (V (algebraMap S R s))
      rw [hV]
      change _ = algebraMap R M (algebraMap S R (VS s))
      rw [← IsScalarTower.algebraMap_apply S R M])
  rw [h]
  rfl

theorem formallyEtale_of_localizations_of_etale {Af Bf S R : Type*} [CommRing Af] [CommRing Bf] [CommRing S] [CommRing R]
    [Algebra Af Bf] [Algebra.Etale Af Bf] [Algebra Af S] [Algebra Af R] [Algebra Bf R] [Algebra S R]
    [IsScalarTower Af S R] [IsScalarTower Af Bf R]
    (p : Submonoid Af) [IsLocalization p S] (M : Submonoid Bf) [IsLocalization M R] :
    Algebra.FormallyEtale S R := by
  have : Algebra.FormallyEtale Bf R := .of_isLocalization M
  have : Algebra.FormallyEtale Af R := .comp Af Bf R
  exact Algebra.FormallyEtale.localization_base p

end Foliation.Curves.GaloisCharts
