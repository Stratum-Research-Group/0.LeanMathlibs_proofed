import Desingularization.WeakFactorization.Fans.IsIsolatedWall.Setting
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

end Desingularization.WeakFactorization.Fans

namespace Desingularization.WeakFactorization.SliceAssembly
open Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization
variable {m : ℕ}

theorem regularFan_ext {A D : RegularFan m} (h : A.cones = D.cones) : A = D := by
  cases A
  cases D
  cases h
  rfl

theorem mem_sliceCones_iff {S : _root_.Desingularization.WeakFactorization.Fans.SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ} {t : ℚ} {ρ : Finset (Fin m → ℤ)} :
    ρ ∈ _root_.Desingularization.WeakFactorization.Fans.sliceCones S F t ↔ ∃ η, _root_.Desingularization.WeakFactorization.Fans.IsUpperCone S F t η ∧ _root_.Desingularization.WeakFactorization.Fans.projImage η = ρ := by
  simp only [_root_.Desingularization.WeakFactorization.Fans.sliceCones, Finset.mem_image, Finset.mem_filter]
  rfl

variable {S : _root_.Desingularization.WeakFactorization.Fans.SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ} {t : ℚ}

def InjectiveOnUpperCones (S : _root_.Desingularization.WeakFactorization.Fans.SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) (t : ℚ) : Prop :=
  ∀ η₁ η₂ u v, _root_.Desingularization.WeakFactorization.Fans.IsUpperCone S F t η₁ → _root_.Desingularization.WeakFactorization.Fans.IsUpperCone S F t η₂ → u ∈ η₁ → v ∈ η₂ → _root_.Desingularization.WeakFactorization.Fans.primitivePart (_root_.Desingularization.WeakFactorization.Fans.projInt u) = _root_.Desingularization.WeakFactorization.Fans.primitivePart (_root_.Desingularization.WeakFactorization.Fans.projInt v) → u = v

theorem image_subset_image_iff (hi : InjectiveOnUpperCones S F t) {η₁ η₂ : Finset (Fin (m + 1) → ℤ)} (h1 : _root_.Desingularization.WeakFactorization.Fans.IsUpperCone S F t η₁) (h2 : _root_.Desingularization.WeakFactorization.Fans.IsUpperCone S F t η₂) :
    _root_.Desingularization.WeakFactorization.Fans.projImage η₁ ⊆ _root_.Desingularization.WeakFactorization.Fans.projImage η₂ ↔ η₁ ⊆ η₂ := by
  constructor
  · intro h u hu
    have hx : _root_.Desingularization.WeakFactorization.Fans.primitivePart (_root_.Desingularization.WeakFactorization.Fans.projInt u) ∈ _root_.Desingularization.WeakFactorization.Fans.projImage η₁ := by
      unfold _root_.Desingularization.WeakFactorization.Fans.projImage
      exact Finset.mem_image_of_mem _ hu
    have hy := h hx
    unfold _root_.Desingularization.WeakFactorization.Fans.projImage at hy
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hy
    have : u = v := hi η₁ η₂ u v h1 h2 hu hv hvu.symm
    exact this ▸ hv
  · intro h
    unfold _root_.Desingularization.WeakFactorization.Fans.projImage
    exact Finset.image_subset_image h

theorem eq_union_of_image_eq_union (hi : InjectiveOnUpperCones S F t) {η ρ U : Finset (Fin (m + 1) → ℤ)} (hη : _root_.Desingularization.WeakFactorization.Fans.IsUpperCone S F t η) (hρ : _root_.Desingularization.WeakFactorization.Fans.IsUpperCone S F t ρ)
    (hU : _root_.Desingularization.WeakFactorization.Fans.IsUpperCone S F t U) (h : _root_.Desingularization.WeakFactorization.Fans.projImage η = _root_.Desingularization.WeakFactorization.Fans.projImage ρ ∪ _root_.Desingularization.WeakFactorization.Fans.projImage U) : η = ρ ∪ U := by
  ext x
  constructor
  · intro hx
    have hfx : _root_.Desingularization.WeakFactorization.Fans.primitivePart (_root_.Desingularization.WeakFactorization.Fans.projInt x) ∈ _root_.Desingularization.WeakFactorization.Fans.projImage η := by
      unfold _root_.Desingularization.WeakFactorization.Fans.projImage
      exact Finset.mem_image_of_mem _ hx
    rw [h, Finset.mem_union] at hfx
    rw [Finset.mem_union]
    rcases hfx with hfx | hfx
    · unfold _root_.Desingularization.WeakFactorization.Fans.projImage at hfx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hfx
      left
      have : x = y := hi η ρ x y hη hρ hx hy hyx.symm
      exact this ▸ hy
    · unfold _root_.Desingularization.WeakFactorization.Fans.projImage at hfx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hfx
      right
      have : x = y := hi η U x y hη hU hx hy hyx.symm
      exact this ▸ hy
  · intro hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · have hfx : _root_.Desingularization.WeakFactorization.Fans.primitivePart (_root_.Desingularization.WeakFactorization.Fans.projInt x) ∈ _root_.Desingularization.WeakFactorization.Fans.projImage η := by
        rw [h, Finset.mem_union]
        left
        unfold _root_.Desingularization.WeakFactorization.Fans.projImage
        exact Finset.mem_image_of_mem _ hx
      unfold _root_.Desingularization.WeakFactorization.Fans.projImage at hfx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hfx
      have : x = y := hi ρ η x y hρ hη hx hy hyx.symm
      exact this ▸ hy
    · have hfx : _root_.Desingularization.WeakFactorization.Fans.primitivePart (_root_.Desingularization.WeakFactorization.Fans.projInt x) ∈ _root_.Desingularization.WeakFactorization.Fans.projImage η := by
        rw [h, Finset.mem_union]
        right
        unfold _root_.Desingularization.WeakFactorization.Fans.projImage
        exact Finset.mem_image_of_mem _ hx
      unfold _root_.Desingularization.WeakFactorization.Fans.projImage at hfx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hfx
      have : x = y := hi U η x y hU hη hx hy hyx.symm
      exact this ▸ hy

end Desingularization.WeakFactorization.SliceAssembly

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

open SliceAssembly in
theorem wall_crossing_of_steps (h1 : ExchangeMove) (h2 : CircuitSplits) (h3 : UpperCircuitSides) (h4 : UpperConesStay) (h5 : UpperConesFlip)
    (h6 : UpperInjective) (hS : SliceIsRegularFan) : WallCrossingIsMove := by
  intro m Δ₀ Δ Δ' S F hΔ hΔ' hcob hproj hgen hnons a b c hac hcb hc hiso A B hA hB
  obtain ⟨σ, ℓ, hcirc, hlin, hℓ⟩ := hc
  obtain ⟨β, hvert, hβ, hposne, hnegne, hposind, hnegind, hsum⟩ := h2 m Δ Δ' S σ hcob hnons hcirc
  have hW : IsIsolatedWall Δ₀ Δ Δ' S F σ β a b c :=
    ⟨hΔ, hΔ', hcob, hproj, hgen, hnons, hcirc, ⟨ℓ, hlin, hℓ⟩, hac, hcb, hiso, hvert, hβ⟩
  have hna : ¬IsWallValue S F a := hiso a le_rfl (le_of_lt (lt_trans hac hcb)) (ne_of_lt hac)
  have hnb : ¬IsWallValue S F b := hiso b (le_of_lt (lt_trans hac hcb)) le_rfl (ne_of_gt hcb)
  have hia : SliceAssembly.InjectiveOnUpperCones S F a := h6 m Δ₀ Δ Δ' S F a hcob hproj hna
  have hib : SliceAssembly.InjectiveOnUpperCones S F b := h6 m Δ₀ Δ Δ' S F b hcob hproj hnb
  obtain ⟨DA, hDA, hDAr, hDAp⟩ := hS m Δ₀ Δ Δ' S F hΔ hΔ' hcob hproj hnons a hna
  have hAD : A = DA := SliceAssembly.regularFan_ext (hA.trans hDA.symm)
  subst hAD
  obtain ⟨hup, hdn, hnotP, hnotN⟩ := h3 m Δ₀ Δ Δ' S F σ β a b c hW
  obtain ⟨hstayA, hstayB⟩ := h4 m Δ₀ Δ Δ' S F σ β a b c hW
  obtain ⟨hflipA, hflipB⟩ := h5 m Δ₀ Δ Δ' S F σ β a b c hW
  set Np : Finset (Fin (m + 1) → ℤ) := {u ∈ σ | 0 < β u} with hNp
  set Pn : Finset (Fin (m + 1) → ℤ) := {u ∈ σ | β u < 0} with hPn
  have memA : ∀ τ, τ ∈ A.cones ↔ ∃ η, IsUpperCone S F a η ∧ projImage η = τ := by
    intro τ; rw [hA]; exact SliceAssembly.mem_sliceCones_iff
  have memB : ∀ τ, τ ∈ B.cones ↔ ∃ η, IsUpperCone S F b η ∧ projImage η = τ := by
    intro τ; rw [hB]; exact SliceAssembly.mem_sliceCones_iff
  have himg_union : ∀ η θ : Finset (Fin (m + 1) → ℤ), projImage (η ∪ θ) = projImage η ∪ projImage θ := by
    intro η θ; unfold projImage; exact Finset.image_union _ _
  refine h1 m Δ₀ A B (projImage Np) (projImage Pn) hDAr hDAp ((memA _).mpr ⟨Np, hup, rfl⟩)
    ((memB _).mpr ⟨Pn, hdn, rfl⟩) ?_ ?_ hsum ?_ ?_
  · unfold projImage; exact hposne.image _
  · unfold projImage; exact hnegne.image _
  · intro τ
    constructor
    · rintro ⟨hτ, hN⟩
      obtain ⟨η, hη, rfl⟩ := (memA _).mp hτ
      have hN' : ¬Np ⊆ η := fun hs => hN ((SliceAssembly.image_subset_image_iff hia hup hη).mpr hs)
      have hηb := hstayA η hη hN'
      refine ⟨(memB _).mpr ⟨η, hηb, rfl⟩, fun hs => hnotP η hη ?_⟩
      exact (SliceAssembly.image_subset_image_iff hib hdn hηb).mp hs
    · rintro ⟨hτ, hP⟩
      obtain ⟨η, hη, rfl⟩ := (memB _).mp hτ
      have hP' : ¬Pn ⊆ η := fun hs => hP ((SliceAssembly.image_subset_image_iff hib hdn hη).mpr hs)
      have hηa := hstayB η hη hP'
      refine ⟨(memA _).mpr ⟨η, hηa, rfl⟩, fun hs => hnotN η hη ?_⟩
      exact (SliceAssembly.image_subset_image_iff hia hup hηa).mp hs
  · intro ρ
    constructor
    · rintro ⟨hρ, hN, hρN⟩
      obtain ⟨η, hη, rfl⟩ := (memA _).mp hρ
      obtain ⟨U, hU, hUe⟩ := (memA _).mp hρN
      have hUeq : U = η ∪ Np := SliceAssembly.eq_union_of_image_eq_union hia hU hη hup hUe
      have hN' : ¬Np ⊆ η := fun hs => hN ((SliceAssembly.image_subset_image_iff hia hup hη).mpr hs)
      have hηb := hstayA η hη hN'
      have hflip := hflipA η (hUeq ▸ hU) hN'
      refine ⟨(memB _).mpr ⟨η, hηb, rfl⟩, fun hs => hnotP η hη ((SliceAssembly.image_subset_image_iff hib hdn hηb).mp hs), ?_⟩
      exact (memB _).mpr ⟨η ∪ Pn, hflip, himg_union η Pn⟩
    · rintro ⟨hρ, hP, hρP⟩
      obtain ⟨η, hη, rfl⟩ := (memB _).mp hρ
      obtain ⟨U, hU, hUe⟩ := (memB _).mp hρP
      have hUeq : U = η ∪ Pn := SliceAssembly.eq_union_of_image_eq_union hib hU hη hdn hUe
      have hP' : ¬Pn ⊆ η := fun hs => hP ((SliceAssembly.image_subset_image_iff hib hdn hη).mpr hs)
      have hηa := hstayB η hη hP'
      have hflip := hflipB η (hUeq ▸ hU) hP'
      refine ⟨(memA _).mpr ⟨η, hηa, rfl⟩, fun hs => hnotN η hη ((SliceAssembly.image_subset_image_iff hia hup hηa).mp hs), ?_⟩
      exact (memA _).mpr ⟨η ∪ Np, hflip, himg_union η Np⟩

end Desingularization.WeakFactorization.Fans
