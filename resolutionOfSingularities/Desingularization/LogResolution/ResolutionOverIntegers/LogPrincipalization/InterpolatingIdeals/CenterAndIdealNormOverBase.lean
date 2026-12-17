import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.UntiltPointRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNormSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BaseRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeTowerRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace CenterTransfer
namespace SupportLocalization

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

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
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem exists_eq_div_of_not_isUnitIn_localizationAt {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {x : K} (hx : x ∈ localizationAt B p)
    (hn : ¬ IsUnitIn (localizationAt B p) x) : ∃ a b : B, a ∈ p ∧ b ∉ p ∧ x = a / b := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  refine ⟨a, b, ?_, hb, rfl⟩
  by_contra ha
  apply hn
  refine ⟨hx, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
  rw [inv_div]
  exact (mem_localizationAt_iff hp).2 ⟨b, a, ha, rfl⟩

theorem not_isUnitIn_localizationAt_div {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {a b : B} (ha : a ∈ p)
    (hb : b ∉ p) : ¬ IsUnitIn (localizationAt B p) ((a : K) / b) := by
  rintro ⟨-, h0, hi⟩
  have ha0 : (a : K) ≠ 0 := fun h => h0 (by rw [h, zero_div])
  rw [inv_div] at hi
  obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_iff hp).1 hi
  have e' : ((b * d : B) : K) = ((a * c : B) : K) := by
    push_cast
    field_simp [coe_ne_zero_of_not_mem hd, ha0] at e
    linear_combination e
  have hbd : b * d = a * c := Subtype.ext e'
  exact (hp.mem_or_mem (hbd ▸ p.mul_mem_right c ha)).elim hb hd

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem exists_dominates_comapBase_of_mem_spec {A : Subalgebra k K} {B : Subalgebra k K'} (hAB : ∀ a ∈ A, algebraMap K K' a ∈ B)
    {R' : Subalgebra k K'} (hR' : R' ∈ spec B) : ∃ R ∈ spec A, Dominates (comapBase (K := K) R') R := by
  obtain ⟨p, hp, rfl⟩ := hR'
  let φ : A →+* B := ((algebraMap K K').comp A.val.toRingHom).codRestrict B (fun a => hAB a a.2)
  have hφ : ∀ a : A, ((φ a : B) : K') = algebraMap K K' a := fun _ => rfl
  haveI := hp
  refine ⟨localizationAt A (p.comap φ), ⟨p.comap φ, Ideal.comap_isPrime φ p, rfl⟩, ?_⟩
  have hle : localizationAt A (p.comap φ) ≤ comapBase (K := K) (localizationAt B p) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · show algebraMap K K' x ∈ localizationAt B p
      exact le_localizationAt B p (hAB x hx)
    · show algebraMap K K' (b : K)⁻¹ ∈ localizationAt B p
      rw [map_inv₀, ← hφ]
      exact Algebra.subset_adjoin (Or.inr ⟨φ b, hb, rfl⟩)
  refine ⟨hle, fun x ⟨hx, hn⟩ => ⟨hle hx, fun hU => ?_⟩⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_div_of_not_isUnitIn_localizationAt (Ideal.comap_isPrime φ p) hx hn
  rw [TorsorLogResolution.BaseRestriction.isUnitIn_comapBase_iff, map_div₀, ← hφ, ← hφ] at hU
  exact not_isUnitIn_localizationAt_div hp ha hb hU

end

end SupportLocalization
end CenterTransfer
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
