import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AdjoinFractionsLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]

theorem mem_residueSubalgebra {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {R : Subalgebra k K} {y : KH} :
    y ∈ residueSubalgebra O ρ R ↔ ∃ x : O, (x : K) ∈ R ∧ ρ x = y := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 h
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact Subalgebra.mem_map.2 ⟨x, hx, rfl⟩

theorem residueSubalgebra_mono {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {R R' : Subalgebra k K} (h : R ≤ R') :
    residueSubalgebra O ρ R ≤ residueSubalgebra O ρ R' := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := mem_residueSubalgebra.1 hy
  exact mem_residueSubalgebra.2 ⟨x, h hx, rfl⟩

theorem isUnitIn_of_residueMap_ne_zero {O : Subalgebra k K} {ρ : O →ₐ[k] KH} (hρ : IsResidueMap O ρ) {x : O} (h : ρ x ≠ 0) :
    IsUnitIn O x :=
  not_not.1 (mt (hρ.2 x).2 h)

theorem residueMap_div {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {x b : K} (hx : x ∈ O) (hb : b ∈ O) (hxb : x / b ∈ O)
    (hb0 : b ≠ 0) (hρb : ρ ⟨b, hb⟩ ≠ 0) : ρ ⟨x / b, hxb⟩ = ρ ⟨x, hx⟩ / ρ ⟨b, hb⟩ := by
  rw [eq_div_iff hρb, ← map_mul]
  congr 1
  apply Subtype.ext
  show x / b * b = x
  field_simp

def residueImage (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (S : Set K) : Set KH :=
  {y | ∃ s ∈ S, ∃ hs : s ∈ O, y = ρ ⟨s, hs⟩}

noncomputable def residueMapOnSubring {O : Subalgebra k K} (ρ : O →ₐ[k] KH) {A : Subalgebra k K} (hAO : A ≤ O) :
    A →+* residueSubalgebra O ρ A :=
  (ρ.toRingHom.comp (Subalgebra.inclusion hAO).toRingHom).codRestrict (residueSubalgebra O ρ A)
    (fun a => mem_residueSubalgebra.2 ⟨⟨a, hAO a.2⟩, a.2, rfl⟩)

theorem coe_residueMapOnSubring_apply {O : Subalgebra k K} (ρ : O →ₐ[k] KH) {A : Subalgebra k K} (hAO : A ≤ O) (a : A) :
    ((residueMapOnSubring ρ hAO a : residueSubalgebra O ρ A) : KH) = ρ ⟨a, hAO a.2⟩ := rfl

theorem residueSubalgebra_localizationAt_comap {O : Subalgebra k K} {ρ : O →ₐ[k] KH} (hρ : IsResidueMap O ρ) {A : Subalgebra k K} (hAO : A ≤ O)
    {P₀ : Ideal (residueSubalgebra O ρ A)} (hP₀ : P₀.IsPrime) :
    localizationAt A (P₀.comap (residueMapOnSubring ρ hAO)) ≤ O ∧
      residueSubalgebra O ρ (localizationAt A (P₀.comap (residueMapOnSubring ρ hAO))) = localizationAt (residueSubalgebra O ρ A) P₀ := by
  have hQ : (P₀.comap (residueMapOnSubring ρ hAO)).IsPrime := Ideal.IsPrime.comap _
  have hle : localizationAt A (P₀.comap (residueMapOnSubring ρ hAO)) ≤ O := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAO hx
    · have h1 : residueMapOnSubring ρ hAO b ≠ 0 := fun h => hb (by
        show residueMapOnSubring ρ hAO b ∈ P₀
        rw [h]; exact zero_mem _)
      have h2 : ρ ⟨b, hAO b.2⟩ ≠ 0 := fun h => h1 (Subtype.ext h)
      exact (isUnitIn_of_residueMap_ne_zero hρ h2).2.2
  refine ⟨hle, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_residueSubalgebra.1 hy
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hQ).1 hx
    have h1 : residueMapOnSubring ρ hAO b ∉ P₀ := hb
    have h1' : residueMapOnSubring ρ hAO b ≠ 0 := fun h => h1 (h ▸ zero_mem _)
    have h2 : ρ ⟨b, hAO b.2⟩ ≠ 0 := fun h => h1' (Subtype.ext h)
    refine (mem_localizationAt_iff hP₀).2 ⟨residueMapOnSubring ρ hAO a, residueMapOnSubring ρ hAO b, h1, ?_⟩
    show ρ x = ρ ⟨a, hAO a.2⟩ / ρ ⟨b, hAO b.2⟩
    have hab : (a : K) / b ∈ O := e ▸ x.2
    rw [← residueMap_div (hAO a.2) (hAO b.2) hab (coe_ne_zero_of_not_mem hb) h2]
    congr 1
    exact Subtype.ext e
  · intro hy
    obtain ⟨α, β, hβ, rfl⟩ := (mem_localizationAt_iff hP₀).1 hy
    obtain ⟨a, ha, hαa⟩ := mem_residueSubalgebra.1 α.2
    obtain ⟨b, hb, hβb⟩ := mem_residueSubalgebra.1 β.2
    have hβ' : residueMapOnSubring ρ hAO ⟨b, hb⟩ = β := Subtype.ext hβb
    have hbQ : (⟨b, hb⟩ : A) ∉ P₀.comap (residueMapOnSubring ρ hAO) := by
      show residueMapOnSubring ρ hAO ⟨b, hb⟩ ∉ P₀
      rw [hβ']; exact hβ
    have hxl : (a : K) / b ∈ localizationAt A (P₀.comap (residueMapOnSubring ρ hAO)) :=
      (mem_localizationAt_iff hQ).2 ⟨⟨a, ha⟩, ⟨b, hb⟩, hbQ, rfl⟩
    have hβ0 : ρ b ≠ 0 := by rw [hβb]; exact coe_ne_zero_of_not_mem hβ
    refine mem_residueSubalgebra.2 ⟨⟨(a : K) / b, hle hxl⟩, hxl, ?_⟩
    rw [residueMap_div a.2 b.2 (hle hxl) (show ((⟨(b : K), hb⟩ : A) : K) ≠ 0 from coe_ne_zero_of_not_mem hbQ) hβ0]
    exact congrArg₂ (· / ·) hαa hβb

theorem exists_residue_mem_spanIn_of_mem_spanIn_insert {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {R' : Subalgebra k K} (hR'O : R' ≤ O) {f : K} {S : Set K}
    (hfO : f ∈ O) (hρf : ρ ⟨f, hfO⟩ = 0) (hSO : S ⊆ O) {x : K} (hx : x ∈ spanIn R' (insert f S)) :
    ∃ hxO : x ∈ O, ρ ⟨x, hxO⟩ ∈ spanIn (residueSubalgebra O ρ R') (residueImage O ρ S) := by
  change x ∈ Submodule.span R' _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨hfO, by rw [hρf]; exact zero_mem (Submodule.span _ _)⟩
    · exact ⟨hSO hy, Submodule.subset_span ⟨y, hy, hSO hy, rfl⟩⟩
  | zero =>
    refine ⟨zero_mem O, ?_⟩
    rw [show (⟨0, zero_mem O⟩ : O) = 0 from rfl, map_zero]
    exact zero_mem (Submodule.span _ _)
  | add y z _ _ hy hz =>
    obtain ⟨hyO, hy⟩ := hy
    obtain ⟨hzO, hz⟩ := hz
    refine ⟨add_mem hyO hzO, ?_⟩
    rw [show (⟨y + z, add_mem hyO hzO⟩ : O) = ⟨y, hyO⟩ + ⟨z, hzO⟩ from rfl, map_add]
    exact add_mem hy hz
  | smul c y _ hy =>
    obtain ⟨hyO, hy⟩ := hy
    have hcO : (c : K) ∈ O := hR'O c.2
    refine ⟨mul_mem hcO hyO, ?_⟩
    have e : ρ ⟨c • y, mul_mem hcO hyO⟩ = ρ ⟨c, hcO⟩ * ρ ⟨y, hyO⟩ := by
      rw [← map_mul]; rfl
    rw [e]
    exact Submodule.smul_mem (Submodule.span _ _)
      (⟨ρ ⟨c, hcO⟩, mem_residueSubalgebra.2 ⟨⟨c, hcO⟩, c.2, rfl⟩⟩ : residueSubalgebra O ρ R') hy

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring
