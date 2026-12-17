import Foliation.AllRanks.Local.Slicing.StronglyGoodIffEssEtaleHolds
import Foliation.AllRanks.Local.Slicing.SliceDerivationsGenerate

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts CodimOne.PowerSeries Slicing

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

private theorem essentiallyEtale_refl_of_isLocalRing (P : Type u) [CommRing P] [IsLocalRing P] : Algebra.EssentiallyEtale P P :=
  ⟨P, inferInstance, inferInstance, inferInstance, maximalIdeal P, inferInstance,
    ⟨(IsLocalization.atUnits P (maximalIdeal P).primeCompl (S := Localization.AtPrime (maximalIdeal P))
      (fun x hx => notMem_maximalIdeal.mp hx)).symm⟩⟩

set_option maxHeartbeats 2000000 in

theorem isFreeStronglyGoodAt_descend_indEtale (K : IntermediateField k E) [Algebra.IsAlgebraic K E] (F : Submodule K (Derivation k K K))
    (hbr : ∀ θ ∈ extendedFoliation K F, ∀ η ∈ extendedFoliation K F, ⁅θ, η⁆ ∈ extendedFoliation K F) (S R : Subalgebra k E) (hind : IsLocalIndEtaleOver S R)
    [IsRegularLocalRing S] [IsLocalRing R] (hft : Algebra.EssFiniteType k S)
    (hfrac : ∀ x ∈ K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) {r : ℕ} (x : Fin r → S) (x' : Fin r → R)
    (hx : ∀ i, (x' i : E) = x i) (hGG : IsFreeStronglyGoodAt K F R x') : IsFreeStronglyGoodAt K F S x := by
  classical
  obtain ⟨hle, hie⟩ := id hind
  letI : Algebra S R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hie' : Algebra.LocalIndEtale S R := hie
  haveI : IsScalarTower k S R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalHom (algebraMap S R) := hie'.1
  haveI : IsRegularLocalRing R := (Curves.LocalToGlobal.regularOfLocalIndEtaleOverRegular S R hie').1
  haveI hff : Module.FaithfullyFlat S R :=
    Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale S S R (essentiallyEtale_refl_of_isLocalRing S) hie' hie'.1
  have hflat : Module.Flat S R := inferInstance
  have hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R := GoodLocus.map_maximalIdeal_eq_of_localIndEtale hie'
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k S).1 hft
  let g : Fin σ.card → S := fun l => (σ.equivFin.symm l : S)
  have hrg : Set.range g = (σ : Set S) := by
    ext z
    constructor
    · rintro ⟨l, rfl⟩; exact (σ.equivFin.symm l).2
    · intro hz; exact ⟨σ.equivFin ⟨z, hz⟩, by simp [g]⟩
  rw [← hrg] at hσ
  let xE : Fin r → E := fun i => (x i : E)
  let co : Derivation k E E →ₗ[E] (Fin (σ.card + r) → E) := logCoordinates (fun l => ((g l : S) : E)) xE
  have huniq : ∀ θ : Derivation k E E, (∀ s ∈ S, θ s = 0) → θ = 0 := fun θ h =>
    derivation_eq_zero_of_vanish_on_subalgebra K S hfrac θ h
  have hΛ : ∀ θ, IsLogDerivationOver S xE θ ↔ ∀ n, co θ n ∈ S := fun θ =>
    isLogDerivationOver_iff_logCoordinates le_rfl g hσ xE (fun i => (x i).2) θ id
  have hΛ' : ∀ θ, IsLogDerivationOver R xE θ ↔ ∀ n, co θ n ∈ R := fun θ =>
    isLogDerivationOver_iff_logCoordinates hle g hσ xE (fun i => hle (x i).2) θ (fun h => derivation_mapsTo_of_isLocalIndEtaleOver_of_mapsTo_into hind h)
  have hinj : ∀ θ : Derivation k E E, co θ = 0 → ∀ s ∈ R, θ s = 0 := by
    intro θ h0
    have hg0 : ∀ l, θ ((g l : S) : E) = 0 := fun l => by
      have := congrFun h0 (Fin.castAdd r l); rwa [logCoordinates_castAdd] at this
    have hS : ∀ s ∈ S, θ s = 0 := by
      intro s hs
      exact derivation_eq_zero_of_localization_generators (A := S) (Set.range g) hσ (θ.compAlgebraMap S)
        (by rintro _ ⟨l, rfl⟩; exact hg0 l) ⟨s, hs⟩
    rw [huniq θ hS]; intro s _; rfl
  have hFEL : ∀ θ : Derivation k E E, (∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)) →
      ∀ n, co θ n ∈ fractionSubfield S := by
    rintro θ ⟨D, -, hD⟩ n
    have hmem := derivation_apply_mem_fractionSubfield K S hfrac θ D hD
    refine Fin.addCases (fun l => ?_) (fun i => ?_) n
    · rw [logCoordinates_castAdd]; exact hmem _ (mem_fractionSubfield_of_mem S (g l).2)
    · rw [logCoordinates_natAdd]
      exact (fractionSubfield S).mul_mem ((fractionSubfield S).inv_mem (mem_fractionSubfield_of_mem S (x i).2)) (hmem _ (mem_fractionSubfield_of_mem S (x i).2))
  have hO'of : ∀ θ, IsLogDerivationOver S xE θ → IsLogDerivationOver R xE θ := fun θ h =>
    (hΛ' θ).2 (fun n => hle ((hΛ θ).1 h n))
  set TT := logFoliationOn K F S x with hTT
  have hlift : ∀ V ∈ TT, ∃ θ ∈ extendedFoliation K F, (∀ s : S, θ s = V s) ∧ IsLogDerivationOver S xE θ := by
    intro V hV
    obtain ⟨hlog, θ, hθ, hθV⟩ := hV
    refine ⟨θ, hθ, hθV, fun s hs => ?_, fun i => ?_⟩
    · rw [hθV ⟨s, hs⟩]; exact (V ⟨s, hs⟩).2
    · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hlog i)
      refine ⟨w, w.2, ?_⟩
      show θ (x i : E) = (x i : E) * w
      rw [hθV (x i), ← hw, Subalgebra.coe_mul, mul_comm]
  have hspec : ∀ V ∈ TT, ∃ θ ∈ extendedFoliation K F, (∀ s : S, θ s = V s) ∧ IsLogDerivationOver S xE θ ∧
      ∀ s : R, ((derivationExtendToExtension K F S R V s : R) : E) = θ s := by
    intro V hV
    obtain ⟨θ, hθ, hθV, hθΛ⟩ := hlift V hV
    exact ⟨θ, hθ, hθV, hθΛ, derivationExtendToExtension_apply huniq hθ hθV (hO'of θ hθΛ).1⟩
  have hextO' : ∀ V ∈ TT, derivationExtendToExtension K F S R V ∈ logFoliationOn K F R x' := by
    intro V hV
    obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec V hV
    refine ⟨fun i => ?_, θ, hθ, fun s => (hsp s).symm⟩
    obtain ⟨w, hw, hw'⟩ := hθΛ.2 i
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨w, hle hw⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hsp, hx, hw', mul_comm]
  have hIsExt : GoodLocus.IsDerivationExtension TT (derivationExtendToExtension K F S R) := by
    refine ⟨fun X hX Y hY => ?_, fun a X hX => ?_, fun X hX f => ?_, fun X hX Y hY => ?_⟩
    · obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec X hX
      obtain ⟨η, hη, hηV, hηΛ, hsq⟩ := hspec Y hY
      apply Derivation.ext
      intro s
      apply Subtype.ext
      have := derivationExtendToExtension_apply (V := X + Y) huniq ((extendedFoliation K F).add_mem hθ hη)
        (fun s => by simp [hθV, hηV]) (fun s hs => R.add_mem ((hO'of θ hθΛ).1 s hs) ((hO'of η hηΛ).1 s hs)) s
      rw [this]
      simp [hsp, hsq]
    · obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec X hX
      apply Derivation.ext
      intro s
      apply Subtype.ext
      have := derivationExtendToExtension_apply (V := a • X) huniq ((extendedFoliation K F).smul_mem (a : E) hθ)
        (fun s => by simp [hθV]) (fun s hs => R.mul_mem (hle a.2) ((hO'of θ hθΛ).1 s hs)) s
      rw [this, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, Subalgebra.coe_mul, hsp]
      rfl
    · obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec X hX
      apply Subtype.ext
      rw [hsp]
      exact hθV f
    · obtain ⟨θ, hθ, hθV, hθΛ, hsp⟩ := hspec X hX
      obtain ⟨η, hη, hηV, hηΛ, hsq⟩ := hspec Y hY
      have hθO' := (hO'of θ hθΛ).1
      have hηO' := (hO'of η hηΛ).1
      apply Derivation.ext
      intro s
      apply Subtype.ext
      have := derivationExtendToExtension_apply (V := ⁅X, Y⁆) huniq (hbr θ hθ η hη)
        (fun s => by
          rw [Derivation.commutator_apply, Derivation.commutator_apply, hηV s, hθV (Y s), hθV s, hηV (X s),
            Subalgebra.coe_sub])
        (fun s hs => by
          rw [Derivation.commutator_apply]
          exact R.sub_mem (hθO' _ (hηO' s hs)) (hηO' _ (hθO' s hs))) s
      rw [this, Derivation.commutator_apply, Derivation.commutator_apply, Subalgebra.coe_sub,
        hsp (derivationExtendToExtension K F S R Y s), hsq s, hsq (derivationExtendToExtension K F S R X s), hsp s]
  have hEq : logFoliationOn K F R x' = GoodLocus.extendedDerivations TT (derivationExtendToExtension K F S R) := by
    apply le_antisymm
    · intro W hW
      exact mem_span_extended_logDerivations_of_flat (x := x) hx co hle hflat hΛ hΛ' hinj huniq (fractionSubfield S) (fun z hz => mem_fractionSubfield_of_mem S hz)
        (fun z hz => (mem_fractionSubfield_iff).1 hz) hFEL hO'of W hW
    · rw [GoodLocus.extendedDerivations, Submodule.span_le]
      rintro _ ⟨V, hV, rfl⟩
      exact hextO' V hV
  have hH : GoodLocus.ExtensionMapsIntoMaximalIdeal TT (derivationExtendToExtension K F S R) := GoodLocus.extensionMapsIntoMaximalIdeal_of_localIndEtale hIsExt hie'
  have hinjTT : ∀ X ∈ TT, (∀ l, X (g l) = 0) → X = 0 := fun X _ h =>
    Derivation.ext (derivation_eq_zero_of_localization_generators (Set.range g) hσ X (by rintro _ ⟨l, rfl⟩; exact h l))
  obtain ⟨_, hfree', hfin', hSG'⟩ := hGG
  rw [hEq] at hfree' hfin' hSG'
  haveI : Module.Finite S TT := module_finite_of_injective_eval g hinjTT
  haveI : Module.Free R (GoodLocus.extendedDerivations TT (derivationExtendToExtension K F S R)) := hfree'
  haveI : Module.Free S TT :=
    module_free_of_free_extendedDerivations (Subalgebra.inclusion_injective hle) hIsExt g hinjTT
  exact ⟨inferInstance, inferInstance, inferInstance, (isStronglyGood_extendedDerivations_iff hm TT hIsExt hH).1 hSG'⟩

end Foliation.AllRanks.Local.Assembly
