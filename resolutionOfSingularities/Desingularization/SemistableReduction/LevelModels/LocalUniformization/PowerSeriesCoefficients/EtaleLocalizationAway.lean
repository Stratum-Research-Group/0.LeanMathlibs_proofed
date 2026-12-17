import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBirationalCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem exists_mul_sub_mem_of_localizationAway {P R S : Type*} [CommRing P] [CommRing R] [CommRing S] (s : P →+* R) (ι : R →+* S) (E : R)
    (hE : IsUnit (ι E)) (hloc : ∀ b : S, ∃ (m : ℕ) (y : R), ι y = ι E ^ m * b) (q : Ideal S) [hq' : q.IsPrime]
    (hq : ∀ y : R, ∃ n d, s d ∉ q.comap ι ∧ s d * y - s n ∈ q.comap ι) :
    ∀ b : S, ∃ n d, ι (s d) ∉ q ∧ ι (s d) * b - ι (s n) ∈ q := by
  intro b
  obtain ⟨m, y, hy⟩ := hloc b
  obtain ⟨n₁, d₁, hd₁, h₁⟩ := hq y
  obtain ⟨n₂, d₂, hd₂, h₂⟩ := hq (E ^ m)
  simp only [Ideal.mem_comap, map_mul, map_sub, map_pow] at hd₁ hd₂ h₁ h₂
  have hu : ι E ^ m ∉ q := fun h => hq'.ne_top (Ideal.eq_top_of_isUnit_mem _ h (hE.pow m))
  have hn₂ : ι (s n₂) ∉ q := by
    intro h
    have h3 : ι (s d₂) * ι E ^ m ∈ q := by
      have := q.add_mem h₂ h; simpa using this
    rcases hq'.mem_or_mem h3 with h' | h'
    · exact hd₂ h'
    · exact hu h'
  refine ⟨n₁ * d₂, d₁ * n₂, ?_, ?_⟩
  · simp only [map_mul]
    intro h
    rcases hq'.mem_or_mem h with h' | h'
    · exact hd₁ h'
    · exact hn₂ h'
  · have e : ι (s (d₁ * n₂)) * b - ι (s (n₁ * d₂)) =
        -(ι (s d₁) * b) * (ι (s d₂) * ι E ^ m - ι (s n₂)) + ι (s d₂) * (ι (s d₁) * ι y - ι (s n₁)) := by
      simp only [map_mul]; rw [hy]; ring
    rw [e]
    exact q.add_mem (q.mul_mem_left _ h₂) (q.mul_mem_left _ h₁)

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

def coeffsIn (A : Subalgebra vk.integer K) : Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {F | HasCoeffsIn (A : Set K) F}
  mul_mem' := by
    classical
    intro F G hF hG d
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => A.mul_mem (hF _) (hG _)
  add_mem' := by
    intro F G hF hG d
    rw [map_add]; exact A.add_mem (hF d) (hG d)
  algebraMap_mem' := by
    intro c d
    classical
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact A.algebraMap_mem c
    · exact A.zero_mem

def localizationAway (B : Subalgebra vk.integer (MvPowerSeries σ K)) (e : MvPowerSeries σ K) (he : e ∈ B) :
    Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {z | ∃ m : ℕ, e ^ m * z ∈ B}
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have := B.mul_mem hm hn
    convert this using 1; ring
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have := B.add_mem (B.mul_mem (B.pow_mem he n) hm) (B.mul_mem (B.pow_mem he m) hn)
    convert this using 1; ring
  algebraMap_mem' := fun c => ⟨0, by simpa using B.algebraMap_mem c⟩

theorem le_localizationAway {B : Subalgebra vk.integer (MvPowerSeries σ K)} {e : MvPowerSeries σ K} {he : e ∈ B} : B ≤ localizationAway B e he :=
  fun z hz => ⟨0, by simpa using hz⟩

theorem exists_adjoin_localizationAway (B₁ B₂ : Subalgebra vk.integer (MvPowerSeries σ K)) {e₁ e₂ g₁ g₂ : MvPowerSeries σ K}
    (he₁ : e₁ ∈ B₁) (hg₁ : g₁ ∈ B₁) (he₂ : e₂ ∈ B₂) (hg₂ : g₂ ∈ B₂)
    (ce₁ : e₁ * e₁⁻¹ = 1) (ce₂ : e₂ * e₂⁻¹ = 1) (cg₁ : g₁ * g₁⁻¹ = 1) (cg₂ : g₂ * g₂⁻¹ = 1)
    (h21 : ∀ x ∈ B₂, ∃ m : ℕ, e₁ ^ m * x ∈ B₁) :
    ∃ E ∈ B₁, (∃ w ∈ Algebra.adjoin vk.integer ((B₁ : Set (MvPowerSeries σ K)) ∪ B₂ ∪
        ({e₁⁻¹, e₂⁻¹, g₁⁻¹, g₂⁻¹} : Set (MvPowerSeries σ K))), E * w = 1) ∧
      ∀ z ∈ Algebra.adjoin vk.integer ((B₁ : Set (MvPowerSeries σ K)) ∪ B₂ ∪
        ({e₁⁻¹, e₂⁻¹, g₁⁻¹, g₂⁻¹} : Set (MvPowerSeries σ K))), ∃ m : ℕ, E ^ m * z ∈ B₁ := by
  obtain ⟨a, ha⟩ := h21 e₂ he₂
  obtain ⟨b, hb⟩ := h21 g₂ hg₂
  have hE : e₁ * (e₁ ^ a * e₂) * (e₁ ^ b * g₂) * g₁ ∈ B₁ :=
    B₁.mul_mem (B₁.mul_mem (B₁.mul_mem he₁ ha) hb) hg₁
  refine ⟨_, hE, ⟨e₁⁻¹ ^ (1 + a + b) * e₂⁻¹ * g₂⁻¹ * g₁⁻¹, ?_, ?_⟩, ?_⟩
  · have h : ∀ x ∈ ({e₁⁻¹, e₂⁻¹, g₁⁻¹, g₂⁻¹} : Set (MvPowerSeries σ K)),
        x ∈ Algebra.adjoin vk.integer ((B₁ : Set (MvPowerSeries σ K)) ∪ B₂ ∪
          ({e₁⁻¹, e₂⁻¹, g₁⁻¹, g₂⁻¹} : Set (MvPowerSeries σ K))) :=
      fun x hx => Algebra.subset_adjoin (Or.inr hx)
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (h _ (by simp)) _) (h _ (by simp))) (h _ (by simp))) (h _ (by simp))
  · calc _ = (e₁ * e₁⁻¹) ^ (1 + a + b) * (e₂ * e₂⁻¹) * (g₂ * g₂⁻¹) * (g₁ * g₁⁻¹) := by ring
      _ = 1 := by rw [ce₁, ce₂, cg₁, cg₂]; simp
  · intro z hz
    refine (show _ ≤ localizationAway B₁ _ hE from Algebra.adjoin_le ?_) hz
    rintro x ((hx | hx) | hx)
    · exact le_localizationAway hx
    · obtain ⟨m, hm⟩ := h21 x hx
      refine ⟨m, ?_⟩
      have := B₁.mul_mem (B₁.pow_mem (B₁.mul_mem (B₁.mul_mem ha hb) hg₁) m) hm
      convert this using 1; ring
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      refine ⟨1, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl
      · have := B₁.mul_mem (B₁.mul_mem ha hb) hg₁
        convert this using 1
        calc _ = (e₁ * e₁⁻¹) * ((e₁ ^ a * e₂) * (e₁ ^ b * g₂) * g₁) := by ring
          _ = _ := by rw [ce₁, one_mul]
      · have := B₁.mul_mem (B₁.mul_mem (B₁.pow_mem he₁ (1 + a)) hb) hg₁
        convert this using 1
        calc _ = (e₂ * e₂⁻¹) * (e₁ ^ (1 + a) * (e₁ ^ b * g₂) * g₁) := by ring
          _ = _ := by rw [ce₂, one_mul]
      · have := B₁.mul_mem (B₁.mul_mem he₁ ha) hb
        convert this using 1
        calc _ = (g₁ * g₁⁻¹) * (e₁ * (e₁ ^ a * e₂) * (e₁ ^ b * g₂)) := by ring
          _ = _ := by rw [cg₁, one_mul]
      · have := B₁.mul_mem (B₁.mul_mem (B₁.mul_mem he₁ ha) (B₁.pow_mem he₁ b)) hg₁
        convert this using 1
        calc _ = (g₂ * g₂⁻¹) * (e₁ * (e₁ ^ a * e₂) * e₁ ^ b * g₁) := by ring
          _ = _ := by rw [cg₂, one_mul]

theorem etale_inclusion_of_localizationAway {B₁ B : Subalgebra vk.integer (MvPowerSeries σ K)} (h : B₁ ≤ B) {E : MvPowerSeries σ K} (hE : E ∈ B₁)
    (hw : ∃ w ∈ B, E * w = 1) (hz : ∀ z ∈ B, ∃ m : ℕ, E ^ m * z ∈ B₁) :
    (Subalgebra.inclusion h).toRingHom.Etale := by
  let _ := (Subalgebra.inclusion h).toRingHom.toAlgebra
  obtain ⟨w, hwB, hw⟩ := hw
  have : IsLocalization.Away (⟨E, hE⟩ : B₁) B := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [map_pow]
      exact IsUnit.pow _ (IsUnit.of_mul_eq_one (b := (⟨w, hwB⟩ : B)) (Subtype.ext hw))
    · intro z
      obtain ⟨m, hm⟩ := hz z z.2
      refine ⟨(⟨E ^ m * z, hm⟩, ⟨⟨E, hE⟩ ^ m, m, rfl⟩), Subtype.ext ?_⟩
      change (z : MvPowerSeries σ K) * E ^ m = E ^ m * z
      ring
    · intro x y hxy
      refine ⟨1, ?_⟩
      have h2 : ((algebraMap B₁ B x : B) : MvPowerSeries σ K) = (algebraMap B₁ B y : B) := by rw [hxy]
      have : x = y := Subtype.ext h2
      rw [this]
  exact Algebra.Etale.of_isLocalizationAway (⟨E, hE⟩ : B₁)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBirationalCharts
