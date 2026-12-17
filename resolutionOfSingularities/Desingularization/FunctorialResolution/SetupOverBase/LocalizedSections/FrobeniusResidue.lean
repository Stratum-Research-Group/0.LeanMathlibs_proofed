import Desingularization.FunctorialResolution.SetupOverBase.ReesTubeSetupCondition
import Desingularization.FunctorialResolution.SetupOverBase.QuotientSmoothness
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBoundCondition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJetConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.SetupOverBase.LocalizedSections

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension

private lemma mem_span_image_mul_idem {K B KB : Type u} [CommRing K] [CommRing B] [CommRing KB]
    [Algebra B KB] (φK : K →+* KB) (P : Set K) (e : K) {z : KB}
    (hz : z ∈ Submodule.span B (φK '' P)) :
    z * φK e ∈ Submodule.span B (φK '' ((fun x => x * e) '' P)) := by
  have hS : φK '' ((fun x => x * e) '' P) = (LinearMap.mulRight B (φK e)) '' (φK '' P) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr ?_
    intro x _
    simp [LinearMap.mulRight_apply, map_mul]
  rw [hS, ← Submodule.map_span]
  exact Submodule.mem_map_of_mem (f := LinearMap.mulRight B (φK e)) hz

set_option maxHeartbeats 1000000 in
theorem canonicalDimension_localization (k : Type u) [Field k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K]
    [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B] (l : ℕ)
    (hfree : Module.Free B (KaehlerDifferential A B)) (hrank : Module.finrank B (KaehlerDifferential A B) = l)
    (φK : K →+* KB) (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (𝔞 IS : Ideal A) (a b : ℕ) (Q : BigradedData A K) (QB : BigradedData B KB) (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS)
    (hQB : IsReesData QB ((𝔞.map (algebraMap A B)) ^ a * (IS.map (algebraMap A B)) ^ b) (IS.map (algebraMap A B)))
    (D : ℕ) (e : K) (he0 : e ∈ Q.piece 0) (he : IsIdempotentElem e)
    (hyp : ∀ Qe : BigradedData A (Localization.Away e), IsRestriction Q e Qe → HasRelativeDimension k Qe D)
    (QBe : BigradedData B (Localization.Away (φK e))) (hRB : IsRestriction QB (φK e) QBe) : HasRelativeDimension k QBe (D + l) := by
  have hmap : (𝔞 ^ a * IS ^ b).map (algebraMap A B) =
      (𝔞.map (algebraMap A B)) ^ a * (IS.map (algebraMap A B)) ^ b := by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow]
  have hQB' : IsReesData QB ((𝔞 ^ a * IS ^ b).map (algebraMap A B)) (IS.map (algebraMap A B)) := by
    rw [hmap]; exact hQB
  obtain ⟨Φ, hΦ⟩ := rees_baseChange_smooth k A K B KB φK hφK (𝔞 ^ a * IS ^ b) IS Q QB hQ hQB'
  have hφa : ∀ x : A, φK (algebraMap A K x) = algebraMap B KB (algebraMap A B x) := fun x =>
    RingHom.congr_fun hφK x
  have hM : ∀ (ν : ℕ × ℕ), ∀ x ∈ Q.piece ν, φK x ∈ QB.piece ν := by
    intro ν x hx
    have h1 := coeff_mem_piece_of_isReesData hQB (Φ (1 ⊗ₜ[A] Q.generator hx)) ν
    rw [hΦ ν x hx 1, map_one, one_mul] at h1
    simpa using h1
  have he' : IsIdempotentElem (φK e) := he.map φK
  have he0' : φK e ∈ QB.piece 0 := hM 0 e he0
  have hRB' := hRB
  obtain ⟨-, hpiece⟩ := hRB
  rw [hasRelativeDimension_iff]
  intro n n' m₁ m₂ h₁ h₂
  have hm₁ : m₁ ∈ (algebraMap KB (Localization.Away (φK e))) '' (QB.piece (n + 1, 0) : Set KB) := by
    rw [← hpiece]; exact h₁
  have hm₂ : m₂ ∈ (algebraMap KB (Localization.Away (φK e))) '' (QB.piece (0, n' + 1) : Set KB) := by
    rw [← hpiece]; exact h₂
  obtain ⟨y₁, hy₁, rfl⟩ := hm₁
  obtain ⟨y₂, hy₂, rfl⟩ := hm₂
  rw [← smoothOfDimension_restriction_iff k QB he0' he' QBe hRB' hy₁ hy₂ h₁ h₂]
  have hw₁ := mul_idempotent_mem_piece QB hy₁ he0'
  have hw₂ := mul_idempotent_mem_piece QB hy₂ he0'
  refine smoothOfDimension_of_span_cover k QB (φK '' ((fun x => x * e) '' (Q.piece (n + 1, 0) : Set K)))
    (φK '' ((fun x => x * e) '' (Q.piece (0, n' + 1) : Set K))) ?_ ?_ hw₁ hw₂
    (mem_span_image_mul_idem φK _ e (mem_span_image_piece_of_baseChange φK hφa hQ QB hM Φ hΦ hy₁))
    (mem_span_image_mul_idem φK _ e (mem_span_image_piece_of_baseChange φK hφa hQ QB hM Φ hΦ hy₂)) ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hM _ _ (mul_idempotent_mem_piece Q hx he0)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hM _ _ (mul_idempotent_mem_piece Q hx he0)
  · rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩
    apply smoothOfDimension_baseChange k hfree hrank φK hφa Q QB hM Φ hΦ
      (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0)
    have hR := restrictData_isRestriction Q e
    have hD := (hasRelativeDimension_iff k _ D).1 (hyp _ hR)
    have hz₁ : algebraMap K (Localization.Away e) x₁ ∈ (restrictData Q e).piece (n + 1, 0) := by
      have := hR.2 (n + 1, 0)
      rw [← SetLike.mem_coe, this]; exact ⟨x₁, hx₁, rfl⟩
    have hz₂ : algebraMap K (Localization.Away e) x₂ ∈ (restrictData Q e).piece (0, n' + 1) := by
      have := hR.2 (0, n' + 1)
      rw [← SetLike.mem_coe, this]; exact ⟨x₂, hx₂, rfl⟩
    exact (smoothOfDimension_restriction_iff k Q he0 he _ hR hx₁ hx₂ hz₁ hz₂).2 (hD _ _ _ _ hz₁ hz₂)

theorem frobeniusSection_residue (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (IS : Ideal A) (q m : ℕ)
    (hm : m ≠ 0) (κ' : powerSubalgebra k IS q →ₐ[k] A ⧸ IS ^ m) (σV : powerSubalgebra k IS q →ₐ[k] A)
    (hκ : ∀ x : A, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k IS q x⟩ = Ideal.Quotient.mk _ (x ^ q))
    (hσ : ∀ c, Ideal.Quotient.mk (IS ^ m) (σV c) = κ' c) (c : powerSubalgebra k IS q) :
    Ideal.Quotient.mk IS (σV c) = (c : A ⧸ IS) := by
  have hle : IS ^ m ≤ IS := Ideal.pow_le_self hm
  have key : ∀ (y : A ⧸ IS) (hy : y ∈ powerSubalgebra k IS q),
      Ideal.Quotient.factorₐ k hle (κ' ⟨y, hy⟩) = y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
      change Ideal.Quotient.factorₐ k hle (κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k IS q x⟩) =
        (Ideal.Quotient.mk IS x) ^ q
      rw [hκ x, ← map_pow]
      exact Ideal.Quotient.factor_mk hle (x ^ q)
    | algebraMap r =>
      change Ideal.Quotient.factorₐ k hle (κ' (algebraMap k (powerSubalgebra k IS q) r)) =
        algebraMap k (A ⧸ IS) r
      rw [AlgHom.commutes, AlgHom.commutes]
    | add x y hx hy ihx ihy =>
      change Ideal.Quotient.factorₐ k hle (κ' (⟨x, hx⟩ + ⟨y, hy⟩)) = x + y
      rw [map_add, map_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      change Ideal.Quotient.factorₐ k hle (κ' (⟨x, hx⟩ * ⟨y, hy⟩)) = x * y
      rw [map_mul, map_mul, ihx, ihy]
  have key' : ∀ c : powerSubalgebra k IS q, Ideal.Quotient.factorₐ k hle (κ' c) = c :=
    fun c => key c.1 c.2
  calc Ideal.Quotient.mk IS (σV c)
      = Ideal.Quotient.factorₐ k hle (Ideal.Quotient.mk (IS ^ m) (σV c)) :=
        (Ideal.Quotient.factor_mk hle (σV c)).symm
    _ = Ideal.Quotient.factorₐ k hle (κ' c) := by rw [hσ c]
    _ = c := key' c

end Desingularization.FunctorialResolution.SetupOverBase.LocalizedSections
