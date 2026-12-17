import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightConditions
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Unramified.LocalStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.EtaleInvariance
open AlgebraicGeometry CategoryTheory Order

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_of_lifting {α β : Type*} [Preorder α] [Preorder β] (f : α → β)
    (H : ∀ x w, f x < w → ∃ z, x < z ∧ f z = w) (x : α) : coheight (f x) ≤ coheight x := by
  suffices h : ∀ n : ℕ, ∀ x, coheight x ≤ n → coheight (f x) ≤ n by
    rcases eq_or_ne (coheight x) ⊤ with ht | ht
    · rw [ht]; exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
      rw [← hn]; exact h n x hn.ge
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [coheight_le_coe_iff]
    intro w hw
    obtain ⟨z, hz, rfl⟩ := H x w hw
    have h1 := (coheight_add_one_le hz).trans hx
    have h2 : (1 : ℕ∞) ≤ 0 := le_trans le_add_self h1
    exact absurd h2 (by simp)
  | succ n ih =>
    intro x hx
    rw [coheight_le_coe_iff]
    intro w hw
    obtain ⟨z, hz, rfl⟩ := H x w hw
    have h1 : coheight z + 1 ≤ (n : ℕ∞) + 1 := by
      have := (coheight_add_one_le hz).trans hx
      exact_mod_cast this
    have h2 : coheight z ≤ n := (WithTop.add_le_add_iff_right ENat.one_ne_top).mp h1
    exact lt_of_le_of_lt (ih z h2) (by exact_mod_cast Nat.lt_succ_self n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.quasiFinite_of_ringHom_etale {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (h : φ.Etale) :
    φ.QuasiFinite := by
  let := φ.toAlgebra
  have : Algebra.Etale R S := h
  exact (inferInstance : Algebra.QuasiFinite R S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.locallyQuasiFinite_of_etale {P Q : Scheme.{u}} (f : P ⟶ Q) [Etale f] : LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.quasiFinite_of_ringHom_etale _ (HasRingHomProperty.appLE @Etale f ‹_› U V e)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.strictMono_of_locallyQuasiFinite {P Q : Scheme.{u}} (f : P ⟶ Q) [LocallyQuasiFinite f] :
    StrictMono (fun x : P => f x) := by
  intro y z hyz
  obtain ⟨h1, h2⟩ := lt_iff_le_not_ge.mp hyz
  have h1' : f z ⤳ f y := Specializes.map h1 f.continuous
  refine lt_iff_le_not_ge.mpr ⟨h1', fun h3 => h2 ?_⟩
  have heq : f z = f y := (h1'.antisymm h3).eq
  have := (f.isDiscrete_preimage_singleton (f z)).to_subtype
  have hs : (⟨z, rfl⟩ : ↥(f ⁻¹' {f z})) ⤳ ⟨y, heq.symm⟩ := (subtype_specializes_iff _ _).mpr h1
  have hzy : z = y := congrArg Subtype.val (specializes_iff_eq.mp hs)
  show y ⤳ z
  rw [hzy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_eq_of_etale : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.EtalePreservesCoheight.{u} := by
  intro P Q f hf x
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.locallyQuasiFinite_of_etale f
  apply le_antisymm
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_of_lifting (fun x : P => f x) (fun x w hw => ?_) x
    obtain ⟨h1, h2⟩ := lt_iff_le_not_ge.mp hw
    obtain ⟨z, hzx, rfl⟩ := Flat.generalizingMap f h1
    refine ⟨z, lt_iff_le_not_ge.mpr ⟨hzx, fun h => h2 ?_⟩, rfl⟩
    exact Specializes.map h f.continuous
  · exact coheight_le_coheight_apply_of_strictMono _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.strictMono_of_locallyQuasiFinite f) x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.EtaleInvariance
