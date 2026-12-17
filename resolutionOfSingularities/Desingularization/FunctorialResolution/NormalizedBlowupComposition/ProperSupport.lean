import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProjective
import Desingularization.FunctorialResolution.CompositionOfNormalizedBlowups
import Desingularization.FunctorialResolution.OfNormalization.NormalizedBlowupOfNormalization
import Desingularization.FunctorialResolution.ReducedBlowup
import Desingularization.FunctorialResolution.SupportPowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def NormalizedBlowupCompClosed : Prop :=
  ∀ (W N XX X' Xp : Scheme.{u}) [IsNoetherian W] [IsReduced W] (ν : N ⟶ W) (𝔞 𝔟 IS : W.IdealSheafData)
    (𝔟₀ : N.IdealSheafData) (n : ℕ) (π₁ : XX ⟶ W) (nn : XX.IdealSheafData) (e : ℕ) (π₂ : X' ⟶ XX)
    (J' : X'.IdealSheafData) (e' : ℕ) (π₃ : Xp ⟶ X'),
    IsNormalization ν → (∃ (B : Scheme.{u}) (β : B ⟶ N), IsNormalizedBlowup β (𝔟.comap ν)) →
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (𝔞.comap ν) →
    𝔟 ≤ IS → IsNowhereDense (𝔟.support : Set W) →
    𝔟.comap ν = (𝔞.comap ν) ^ n * 𝔟₀ → (𝔟₀.support : Set N) ⊆ (IS.comap ν).support →
    IsNormalizedBlowup π₁ 𝔟 →
    (IS.comap π₁) ^ e ≤ nn → IsNowhereDense (nn.support : Set XX) → IsNormalizedBlowup π₂ nn →
    (IS.comap (π₂ ≫ π₁)) ^ e' ≤ J' → IsNowhereDense (J'.support : Set X') → IsNormalizedBlowup π₃ J' →
    ∃ ρ₁ : XX ⟶ N, ρ₁ ≫ ν = π₁ ∧ IsNormalizedBlowup ρ₁ (𝔟.comap ν) ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ d₁ : ℕ, ∀ d' ≥ d₁,
      IsNormalizedBlowup (π₃ ≫ π₂ ≫ ρ₁) (Composition.composedIdeal (π₂ ≫ ρ₁) (Composition.composedIdeal ρ₁ (𝔟.comap ν) nn d) J' d') ∧
      ∃ KK₀ : N.IdealSheafData,
        Composition.composedIdeal (π₂ ≫ ρ₁) (Composition.composedIdeal ρ₁ (𝔟.comap ν) nn d) J' d' = (𝔞.comap ν) ^ (n * d * d') * KK₀ ∧
        (KK₀.support : Set N) ⊆ (IS.comap ν).support

end Desingularization.FunctorialResolution.Ingredients

namespace Desingularization.FunctorialResolution.NormalizedBlowupComposition

open Ingredients

theorem isProper_of_isNormalizedBlowup {S X : Scheme.{u}} [IsLocallyNoetherian S] {π : X ⟶ S} {K : S.IdealSheafData}
    (h : IsNormalizedBlowup π K) : IsProper π := by
  obtain ⟨B, b, ν, hb, rfl, hfin, -, -⟩ := h
  haveI : IsFinite ν := hfin
  haveI : IsProper b := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  infer_instance

theorem mem_support_mul {X : Scheme.{u}} {A B : X.IdealSheafData} {x : X} (h : x ∈ ((A * B).support : Set X)) :
    x ∈ (A.support : Set X) ∨ x ∈ (B.support : Set X) := by
  simpa [Scheme.IdealSheafData.support_mul] using h

theorem mem_support_of_mem_support_pow {X : Scheme.{u}} {A : X.IdealSheafData} {k : ℕ} {x : X}
    (h : x ∈ ((A ^ k).support : Set X)) : x ∈ (A.support : Set X) := by
  exact Desingularization.FunctorialResolution.support_pow_le A k h

theorem mem_support_comap_iff {X Y : Scheme.{u}} {f : X ⟶ Y} {A : Y.IdealSheafData} {x : X} :
    x ∈ ((A.comap f).support : Set X) ↔ f x ∈ (A.support : Set Y) := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

theorem mem_support_of_pow_le {X : Scheme.{u}} {I J : X.IdealSheafData} {e : ℕ} (h : I ^ e ≤ J) {x : X}
    (hx : x ∈ (J.support : Set X)) : x ∈ (I.support : Set X) := by
  exact mem_support_of_mem_support_pow (Scheme.IdealSheafData.support_antitone h hx)

theorem mem_support_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) {x : X}
    (hx : x ∈ (J.support : Set X)) : x ∈ (I.support : Set X) := by
  exact Scheme.IdealSheafData.support_antitone h hx

end Desingularization.FunctorialResolution.NormalizedBlowupComposition

namespace Desingularization.FunctorialResolution

open Ingredients NormalizedBlowupComposition

private lemma support_map_subset_of_forall {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (M : X.IdealSheafData) (S : Y.IdealSheafData) (h : ∀ x ∈ (M.support : Set X), f x ∈ (S.support : Set Y)) :
    ((M.map f).support : Set Y) ⊆ S.support := by
  rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
  refine closure_minimal ?_ S.support.isClosed
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

private lemma map_comap_pow_mul_factor (hP : NormalizedBlowupIsProjective.{u}) {S Y : Scheme.{u}} [IsNoetherian S]
    (hS : IsNormalScheme S) {π : Y ⟶ S} {K : S.IdealSheafData} (hK : IsNowhereDense (K.support : Set S))
    (hπ : IsNormalizedBlowup π K) {A : S.IdealSheafData}
    (hA : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor A)
    (K₀ : S.IdealSheafData) (m d : ℕ) (J : Y.IdealSheafData) :
    ((((A ^ m * K₀).comap π) ^ d) * J).map π = A ^ (m * d) * ((((K₀.comap π) ^ d) * J).map π) := by
  rw [Scheme.IdealSheafData.comap_mul, mul_pow, ← Scheme.IdealSheafData.comap_pow (A ^ m) π d, ← pow_mul,
    mul_assoc]
  exact hP S Y π K (A ^ (m * d)) _ hS hK hπ (Composition.isEffectiveCartier_pow hA _)

theorem normalizedBlowupCompClosed_of (hNU : NormalizationUnique.{u}) (hP : NormalizedBlowupIsProjective.{u}) : NormalizedBlowupCompClosed.{u} := by
  intro W N XX X' Xp _ _ ν 𝔞 𝔟 IS 𝔟₀ n π₁ nn e π₂ J' e' π₃ hν hβ h𝔞 h𝔟IS h𝔟nd hfac h𝔟₀ hπ₁ hnn hnnd hπ₂
    hJ' hJ'nd hπ₃
  obtain ⟨hνfin, hNnorm, U, -, hUiso, hUpre⟩ := id hν
  haveI : IsFinite ν := hνfin
  haveI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian ν
  haveI : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace ν
  haveI : IsNoetherian N := { toIsLocallyNoetherian := ‹_›, toCompactSpace := ‹_› }
  haveI : IsReduced N := IntegralClosurePowers.isReduced_of_isNormalScheme hNnorm
  
  obtain ⟨B, β, hβnb⟩ := hβ
  obtain ⟨B₁, b₁, μ, hb₁, hμb, hμfin, hXXnorm, U₁, hU₁d, hU₁iso, hU₁pre⟩ := id hπ₁
  haveI : IsProper b₁ := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb₁
  haveI : IsLocallyNoetherian B₁ := LocallyOfFiniteType.isLocallyNoetherian b₁
  haveI : IsReduced B₁ := (isReduced_of_isBlowup W B₁ b₁ 𝔟 hb₁ inferInstance).1
  obtain ⟨ν', hν'b, hν'⟩ := normalizedBlowup_of_normalization W B₁ N B ν 𝔟 b₁ β hν h𝔟nd hb₁ hβnb
  have hμ : IsNormalization μ := ⟨hμfin, hXXnorm, U₁, hU₁d, hU₁iso, hU₁pre⟩
  obtain ⟨eXB, heXB⟩ := hNU B₁ XX B μ ν' hμ hν'
  set ρ₁ : XX ⟶ N := eXB.hom ≫ β with hρ₁def
  have hρν : ρ₁ ≫ ν = π₁ := by
    rw [hρ₁def, Category.assoc, ← hν'b, ← Category.assoc, heXB, hμb]
  have hρnb : IsNormalizedBlowup ρ₁ (𝔟.comap ν) := NormalizedTower.isNormalizedBlowup_iso_comp eXB hβnb
  haveI : IsProper ρ₁ := isProper_of_isNormalizedBlowup hρnb
  
  have hbν_nd : IsNowhereDense ((𝔟.comap ν).support : Set N) := by
    haveI := hUiso
    have hset : ((𝔟.comap ν).support : Set N) = ν.base ⁻¹' (𝔟.support : Set W) :=
      Set.ext fun x => mem_support_comap_iff
    rw [hset]
    exact NormalizedTower.isNowhereDense_preimage_of_isIso_restrict ν U hUpre 𝔟.support.isClosed h𝔟nd
  have hsupp1 : (nn.support : Set XX) ⊆ ((𝔟.comap ν).comap ρ₁).support := by
    intro x hx
    have hx' : x ∈ ((IS.comap π₁).support : Set XX) := mem_support_of_pow_le hnn hx
    rw [← Scheme.IdealSheafData.comap_comp, hρν]
    exact mem_support_comap_iff.mpr (mem_support_of_le h𝔟IS (mem_support_comap_iff.mp hx'))
  
  obtain ⟨d₀, hd₀⟩ := normalizedBlowup_comp N XX X' ρ₁ π₂ (𝔟.comap ν) nn hbν_nd hnnd
    (fun x _ => hNnorm x) hsupp1 hρnb hπ₂
  
  have hC : ∀ d : ℕ, Composition.composedIdeal ρ₁ (𝔟.comap ν) nn d =
      (𝔞.comap ν) ^ (n * d) * ((((𝔟₀.comap ρ₁) ^ d) * nn).map ρ₁) := by
    intro d
    show ((((𝔟.comap ν).comap ρ₁) ^ d) * nn).map ρ₁ = _
    rw [hfac]
    exact map_comap_pow_mul_factor hP hNnorm hbν_nd hρnb h𝔞 𝔟₀ n d nn
  have hK₀ : ∀ d : ℕ, (((((𝔟₀.comap ρ₁) ^ d) * nn).map ρ₁).support : Set N) ⊆ (IS.comap ν).support := by
    intro d
    refine support_map_subset_of_forall ρ₁ _ _ fun x hx => ?_
    rcases mem_support_mul hx with hx | hx
    · exact h𝔟₀ (mem_support_comap_iff.mp (mem_support_of_mem_support_pow hx))
    · have hx' : x ∈ ((IS.comap π₁).support : Set XX) := mem_support_of_pow_le hnn hx
      rw [← hρν, Scheme.IdealSheafData.comap_comp] at hx'
      exact mem_support_comap_iff.mp hx'
  refine ⟨ρ₁, hρν, hρnb, max d₀ 1, fun d hd => ?_⟩
  have hd0 : d₀ ≤ d := le_of_max_le_left hd
  have hd1 : d ≠ 0 := Nat.one_le_iff_ne_zero.mp (le_of_max_le_right hd)
  have hCnb := hd₀ d hd0
  haveI : IsProper (π₂ ≫ ρ₁) := isProper_of_isNormalizedBlowup hCnb
  have hCnd : IsNowhereDense ((Composition.composedIdeal ρ₁ (𝔟.comap ν) nn d).support : Set N) :=
    hbν_nd.mono (Composition.support_composedIdeal_subset ρ₁ (𝔟.comap ν) nn hsupp1 d)
  have hψν : (π₂ ≫ ρ₁) ≫ ν = π₂ ≫ π₁ := by rw [Category.assoc, hρν]
  have hsupp2 : (J'.support : Set X') ⊆
      ((Composition.composedIdeal ρ₁ (𝔟.comap ν) nn d).comap (π₂ ≫ ρ₁)).support := by
    intro y hy
    have hy' : y ∈ ((IS.comap (π₂ ≫ π₁)).support : Set X') := mem_support_of_pow_le hJ' hy
    rw [← hψν, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at hy'
    have hIS : ν (ρ₁ (π₂ y)) ∈ (IS.support : Set W) :=
      mem_support_comap_iff.mp (mem_support_comap_iff.mp (mem_support_comap_iff.mp hy'))
    have h𝔟y : π₂ y ∈ ((((𝔟.comap ν).comap ρ₁) ^ d * nn).support : Set XX) := by
      have hpow : π₂ y ∈ ((((𝔟.comap ν).comap ρ₁) ^ d).support : Set XX) := by
        rw [Scheme.IdealSheafData.support_pow _ _ hd1]
        exact mem_support_comap_iff.mpr (mem_support_comap_iff.mpr (mem_support_of_le h𝔟IS hIS))
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
      exact Set.mem_union_left _ hpow
    rw [Scheme.IdealSheafData.comap_comp]
    refine mem_support_comap_iff.mpr (mem_support_comap_iff.mpr ?_)
    show ρ₁ (π₂ y) ∈ (((((𝔟.comap ν).comap ρ₁) ^ d * nn).map ρ₁).support : Set N)
    rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
    exact subset_closure ⟨π₂ y, h𝔟y, rfl⟩
  
  obtain ⟨d₁, hd₁⟩ := normalizedBlowup_comp N X' Xp (π₂ ≫ ρ₁) π₃ _ J' hCnd hJ'nd
    (fun x _ => hNnorm x) hsupp2 hCnb hπ₃
  refine ⟨d₁, fun d' hd' => ⟨hd₁ d' hd', ?_⟩⟩
  refine ⟨((((((𝔟₀.comap ρ₁) ^ d) * nn).map ρ₁).comap (π₂ ≫ ρ₁)) ^ d' * J').map (π₂ ≫ ρ₁), ?_, ?_⟩
  · show ((((Composition.composedIdeal ρ₁ (𝔟.comap ν) nn d).comap (π₂ ≫ ρ₁)) ^ d') * J').map (π₂ ≫ ρ₁) = _
    rw [hC d]
    exact map_comap_pow_mul_factor hP hNnorm hCnd hCnb h𝔞 _ (n * d) d' J'
  · refine support_map_subset_of_forall (π₂ ≫ ρ₁) _ _ fun x hx => ?_
    rcases mem_support_mul hx with hx | hx
    · exact hK₀ d (mem_support_comap_iff.mp (mem_support_of_mem_support_pow hx))
    · have hx' : x ∈ ((IS.comap (π₂ ≫ π₁)).support : Set X') := mem_support_of_pow_le hJ' hx
      rw [← hψν, Scheme.IdealSheafData.comap_comp] at hx'
      exact mem_support_comap_iff.mp hx'

end Desingularization.FunctorialResolution
