import Mathlib
import Foliation.AllRanks.Local.Slicing.DerivationsFractionField

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts CodimOne.PowerSeries Slicing

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {A B : Subalgebra k E} [Algebra A B]
  [IsScalarTower k A B] [IsScalarTower A B E] [Algebra.FormallyEtale A B]

theorem derivation_mapsTo_extension_of_mapsTo_extension (θ : Derivation k E E) (h : ∀ a ∈ A, θ a ∈ B) : ∀ b ∈ B, θ b ∈ B := by
  let D : Derivation k A B := Derivation.mk'
    { toFun := fun a => ⟨θ a, h a a.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_add, Algebra.smul_def, Subalgebra.coe_mul,
        coe_algebraMap_inclusion, Derivation.leibniz, Algebra.algebraMap_self, RingHom.id_apply]))
  obtain ⟨D', hD'⟩ := Curves.GaloisCharts.derivation_extend_of_formallyEtale (R := k) (S := A) (T := B) (M := B) D
  have key := derivationToField_ext_of_formallyEtale (A := A) (B := B) (θ.compAlgebraMap B) ((Algebra.linearMap B E).compDer D') (fun a => by
    rw [Derivation.compAlgebraMap_apply, ← IsScalarTower.algebraMap_apply]
    show θ (algebraMap A E a) = ((D' (algebraMap A B a) : B) : E)
    rw [hD' a]; rfl)
  intro b hb
  have h2 := congrArg (fun D : Derivation k B E => D ⟨b, hb⟩) key
  have h3 : θ b = ((D' ⟨b, hb⟩ : B) : E) := h2
  rw [h3]; exact (D' _).2

end Gen

section Co

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def evalDerivation (a : E) : Derivation k E E →ₗ[E] E where
  toFun θ := θ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def logCoordinates {s r : ℕ} (g : Fin s → E) (x : Fin r → E) : Derivation k E E →ₗ[E] (Fin (s + r) → E) :=
  LinearMap.pi (Fin.append (fun l => evalDerivation (g l)) (fun i => (x i)⁻¹ • evalDerivation (x i)))

theorem logCoordinates_castAdd {s r : ℕ} (g : Fin s → E) (x : Fin r → E) (θ : Derivation k E E) (l : Fin s) :
    logCoordinates g x θ (Fin.castAdd r l) = θ (g l) := by
  simp [logCoordinates, evalDerivation]

theorem logCoordinates_natAdd {s r : ℕ} (g : Fin s → E) (x : Fin r → E) (θ : Derivation k E E) (i : Fin r) :
    logCoordinates g x θ (Fin.natAdd s i) = (x i)⁻¹ * θ (x i) := by
  simp [logCoordinates, evalDerivation]

theorem isLogDerivationOver_iff_logCoordinates {S N : Subalgebra k E} (hSN : S ≤ N) {s r : ℕ} (g : Fin s → S)
    (hσ : ∀ z : S, ∃ t ∈ Algebra.adjoin k (Set.range g), IsUnit t ∧ z * t ∈ Algebra.adjoin k (Set.range g))
    (x : Fin r → E) (hxN : ∀ i, x i ∈ N) (θ : Derivation k E E)
    (hpres : (∀ z ∈ S, θ z ∈ N) → ∀ z ∈ N, θ z ∈ N) :
    IsLogDerivationOver N x θ ↔ ∀ n, logCoordinates (fun l => (g l : E)) x θ n ∈ N := by
  rw [Fin.forall_fin_add]
  simp only [logCoordinates_castAdd, logCoordinates_natAdd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => h1 _ (hSN (g l).2), fun i => ?_⟩
    obtain ⟨w, hw, he⟩ := h2 i
    by_cases hx : x i = 0
    · rw [hx, inv_zero, zero_mul]; exact N.zero_mem
    · rw [he, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]; exact hw
  · rintro ⟨h1, h2⟩
    refine ⟨hpres (derivation_apply_mem_of_localization_generators hSN _ hσ θ (by rintro _ ⟨l, rfl⟩; exact h1 l)), fun i => ⟨_, h2 i, ?_⟩⟩
    by_cases hx : x i = 0
    · rw [hx, map_zero, zero_mul]
    · rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]

end Co

section Main

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

set_option maxHeartbeats 1000000 in

theorem logFoliationOn_essentiallyEtale_eq_span (K : IntermediateField k E) [Algebra.IsAlgebraic K E] (F : Submodule K (Derivation k K K))
    (S S' : Subalgebra k E) (hle : S ≤ S') (hfrac : ∀ x ∈ K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b)
    (hft : Algebra.EssFiniteType k S) (hloc : IsLocalHom (Subalgebra.inclusion hle))
    (hess : @Algebra.EssentiallyEtale S S' _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra) {r : ℕ} (x : Fin r → S) :
    letI : Algebra S S' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower S S' E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : Algebra.FormallyEtale S S' := Curves.LocalToGlobal.essentiallyEtale_formallyEtale hess
    logFoliationOn K F S' (fun i => Subalgebra.inclusion hle (x i)) = GoodLocus.extendedDerivations (logFoliationOn K F S x) (extendDerivation (A := S) (B := S')) := by
  classical
  letI : Algebra S S' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower S S' E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale S S' := Curves.LocalToGlobal.essentiallyEtale_formallyEtale hess
  haveI : IsLocalHom (algebraMap S S') := ⟨fun a ha => hloc.map_nonunit a ha⟩
  have hflat : Module.Flat S S' := Algebra.flat_of_localIndEtale (GoodLocus.localIndEtale_of_essentiallyEtale hess)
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
  have hΛ' : ∀ θ, IsLogDerivationOver S' xE θ ↔ ∀ n, co θ n ∈ S' := fun θ =>
    isLogDerivationOver_iff_logCoordinates hle g hσ xE (fun i => hle (x i).2) θ (derivation_mapsTo_extension_of_mapsTo_extension (A := S) (B := S') θ)
  have hinj : ∀ θ : Derivation k E E, co θ = 0 → ∀ s ∈ S', θ s = 0 := by
    intro θ h0
    have hg0 : ∀ l, θ ((g l : S) : E) = 0 := fun l => by
      have := congrFun h0 (Fin.castAdd r l); rwa [logCoordinates_castAdd] at this
    have hS : ∀ s ∈ S, θ s = 0 := by
      intro s hs
      exact derivation_eq_zero_of_localization_generators (A := S) (Set.range g) hσ (θ.compAlgebraMap S)
        (by rintro _ ⟨l, rfl⟩; exact hg0 l) ⟨s, hs⟩
    exact derivation_eq_zero_on_extension_of_eq_zero (A := S) (B := S') θ hS
  have hFEL : ∀ θ : Derivation k E E, (∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)) →
      ∀ n, co θ n ∈ fractionSubfield S := by
    rintro θ ⟨D, -, hD⟩ n
    have hmem := derivation_apply_mem_fractionSubfield K S hfrac θ D hD
    refine Fin.addCases (fun l => ?_) (fun i => ?_) n
    · rw [logCoordinates_castAdd]; exact hmem _ (mem_fractionSubfield_of_mem S (g l).2)
    · rw [logCoordinates_natAdd]
      exact (fractionSubfield S).mul_mem ((fractionSubfield S).inv_mem (mem_fractionSubfield_of_mem S (x i).2)) (hmem _ (mem_fractionSubfield_of_mem S (x i).2))
  have hO'of : ∀ θ, IsLogDerivationOver S xE θ → IsLogDerivationOver S' xE θ := fun θ h =>
    ⟨derivation_mapsTo_extension_of_mapsTo (A := S) (B := S') θ h.1, fun i => by
      obtain ⟨w, hw, he⟩ := h.2 i; exact ⟨w, hle hw, he⟩⟩
  have hA := mem_span_extended_logDerivations_of_flat (K := K) (F := F) (x := x) (x' := fun i => Subalgebra.inclusion hle (x i))
    (fun i => rfl) co hle hflat hΛ hΛ' hinj huniq (fractionSubfield S) (fun z hz => mem_fractionSubfield_of_mem S hz) (fun z hz => hz)
    hFEL hO'of
  have hlift : ∀ V ∈ logFoliationOn K F S x, ∃ θ ∈ extendedFoliation K F, (∀ s : S, θ s = V s) ∧ (∀ s ∈ S, θ s ∈ S) := by
    intro V hV
    obtain ⟨-, θ, hθ, hθV⟩ := hV
    exact ⟨θ, hθ, hθV, fun s hs => by rw [hθV ⟨s, hs⟩]; exact (V ⟨s, hs⟩).2⟩
  have hagree : ∀ V ∈ logFoliationOn K F S x, derivationExtendToExtension K F S S' V = extendDerivation V := by
    intro V hV
    obtain ⟨θ, hθ, hθV, hθS⟩ := hlift V hV
    have hres : derivationRestrict S θ hθS = V := Derivation.ext fun s => Subtype.ext (hθV s)
    apply Derivation.ext; intro s; apply Subtype.ext
    rw [derivationExtendToExtension_apply huniq hθ hθV (derivation_mapsTo_extension_of_mapsTo (A := S) (B := S') θ hθS) s,
      derivation_apply_eq_extendDerivation_restrict (A := S) (B := S') θ hθS s, hres]
  have hspan : GoodLocus.extendedDerivations (logFoliationOn K F S x) (derivationExtendToExtension K F S S') = GoodLocus.extendedDerivations (logFoliationOn K F S x) (extendDerivation (A := S) (B := S')) := by
    unfold GoodLocus.extendedDerivations; congr 1; exact Set.image_congr (fun V hV => hagree V hV)
  apply le_antisymm
  · intro W hW; rw [← hspan]; exact hA W hW
  · rw [GoodLocus.extendedDerivations, Submodule.span_le]
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨θ, hθ, hθV, hθS⟩ := hlift V hV
    have hres : derivationRestrict S θ hθS = V := Derivation.ext fun s => Subtype.ext (hθV s)
    have hsp : ∀ s : S', ((extendDerivation (B := S') V s : S') : E) = θ s := fun s => by
      rw [derivation_apply_eq_extendDerivation_restrict (A := S) (B := S') θ hθS s, hres]
    refine ⟨fun i => ?_, θ, hθ, fun s => (hsp s).symm⟩
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hV.1 i)
    rw [Ideal.mem_span_singleton']
    refine ⟨Subalgebra.inclusion hle w, ?_⟩
    have h1 : extendDerivation (B := S') V (algebraMap S S' (x i)) = algebraMap S S' (V (x i)) := extendDerivation_algebraMap (B := S') V (x i)
    show Subalgebra.inclusion hle w * Subalgebra.inclusion hle (x i) = extendDerivation (B := S') V (algebraMap S S' (x i))
    rw [h1, ← hw, map_mul]
    rfl

end Main

end Foliation.AllRanks.Local.Slicing
