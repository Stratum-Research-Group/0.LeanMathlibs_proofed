import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CenterRingClosure
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PIndependentSubalgebras
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPBasis
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

theorem exists_finiteType_center_with_pBasis (p : ℕ) [Fact p.Prime] [CharP Ω p] (κ F K : Subfield Ω) (hff : (frobenius κ p).Finite)
    {ι : Type} [Fintype ι] [DecidableEq ι] (t' τ : ι → Ω) (r : ℕ) (σ : Fin r → ι) (U : Finset ι) (S : Subalgebra κ Ω)
    (T₂ TB : Finset Ω) (hr : 0 < r) (hSLeF : ∀ x ∈ S, x ∈ F) (hκK : κ ≤ K)
    (hv : ∀ f ∈ S, normValuation Ω f ≤ 1) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (hI : ∀ a : (ι → Fin p) → Ω, (∀ I, a I ∈ F) → ∑ I, pMonomial p t' I * a I ^ p = 0 → ∀ I, a I = 0) (ht'S : ∀ i, t' i ∈ S)
    (hS' : PSpansWithin p (S : Set Ω) t') (hσ : ∀ i, σ i ∈ U) (hU : ∀ i ∈ U, normValuation Ω (t' i) < 1)
    (hres : ∀ a : (ι → Fin p) → Ω, (∀ I, a I ∈ S) →
      normValuation Ω (∑ I ∈ Finset.univ.filter (fun I : ι → Fin p => ∀ i ∈ U, (I i : ℕ) = 0), pMonomial p t' I * a I ^ p) < 1 →
      ∀ I : ι → Fin p, (∀ i ∈ U, (I i : ℕ) = 0) → normValuation Ω (a I) < 1)
    (hpr : ∀ i, ∀ a ∈ S, ∀ b ∈ S, (∃ y ∈ S, a * b = t' (σ i) * y) → (∃ y ∈ S, a = t' (σ i) * y) ∨ ∃ y ∈ S, b = t' (σ i) * y)
    (h2B : T₂ ⊆ TB) (hBS : Algebra.adjoin κ (TB : Set Ω) ≤ S)
    (hK : ∀ f, f ∈ K ↔ ∃ g ∈ Algebra.adjoin κ (T₂ : Set Ω), ∃ h ∈ Algebra.adjoin κ (T₂ : Set Ω), f = g / h)
    (hτ : ∀ i, τ i ∈ Algebra.adjoin κ (T₂ : Set Ω))
    (hτc : PSpansWithin p (centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω)) τ)
    (hBd : ∀ f ∈ TB, ∃ b ∈ Algebra.adjoin κ (T₂ : Set Ω), IsUnitTimesMonomial (normValuation Ω) S (fun i => t' (σ i)) b ∧
      f * b ∈ Algebra.adjoin κ (T₂ : Set Ω))
    (hden : ∀ i, ∃ g ∈ TB, ∃ z ∈ S, t' i = g + (∏ i, t' (σ i)) ^ p * z) :
    ∃ (T' : Finset Ω) (R : Subalgebra κ Ω) (t : ι → Ω), (R : Set Ω) = centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T' : Set Ω) : Set Ω) ∧
      (∀ f ∈ TB, f ∈ Algebra.adjoin κ (T' : Set Ω)) ∧ R ≤ S ∧ (∀ f ∈ T', f ∈ K) ∧ (∀ i, t i ∈ R) ∧
      (∀ i, ∃ z ∈ S, t i = t' i + (∏ l, t' (σ l)) ^ p * z) ∧ (∀ i, ∃ e ∈ S, normValuation Ω e = 1 ∧ t (σ i) = t' (σ i) * e) ∧
      PSpansWithin p (R : Set Ω) t ∧ (∀ f ∈ K, ∃! a : (ι → Fin p) → Ω, (∀ I, a I ∈ K) ∧ f = ∑ I, pMonomial p t I * a I ^ p) ∧
      (∀ f ∈ R, normValuation Ω f < 1 → ∃ a : ι → Ω, (∀ i, a i ∈ R) ∧ f = ∑ i ∈ U, a i * t i) ∧
      (∀ b ∈ R, IsUnitTimesMonomial (normValuation Ω) S (fun i => t' (σ i)) b → IsUnitTimesMonomial (normValuation Ω) R (fun i => t (σ i)) b) ∧
      ∀ f ∈ R, ∃ b ∈ Algebra.adjoin κ (T₂ : Set Ω), IsUnitTimesMonomial (normValuation Ω) S (fun i => t' (σ i)) b ∧
        f * b ∈ Algebra.adjoin κ (T₂ : Set Ω) := by
  classical
  have hκF : κ ≤ F := fun c hc => hSLeF c (S.algebraMap_mem ⟨c, hc⟩)
  letI : Algebra κ F := (Subfield.inclusion hκF).toAlgebra
  let j : F →ₐ[κ] Ω := { F.subtype with commutes' := fun _ => rfl }
  have hj : Function.Injective j := Subtype.val_injective
  let v : Valuation F ℝ≥0 := (normValuation Ω).comap F.subtype
  have h2S : Algebra.adjoin κ (T₂ : Set Ω) ≤ S := (Algebra.adjoin_mono (Finset.coe_subset.2 h2B)).trans hBS
  have fg : ∀ T : Finset Ω, Algebra.adjoin κ (T : Set Ω) ≤ S → ((Algebra.adjoin κ (T : Set Ω)).comap j).FG := fun T hT => by
    refine Subalgebra.fg_def.2 ⟨j ⁻¹' T, T.finite_toSet.preimage hj.injOn, ?_⟩
    have : (Algebra.adjoin κ (j ⁻¹' (T : Set Ω))).map j = Algebra.adjoin κ (T : Set Ω) := by
      rw [AlgHom.map_adjoin, Set.image_preimage_eq_of_subset]
      exact fun x hx => ⟨⟨x, hSLeF x (hT (Algebra.subset_adjoin hx))⟩, rfl⟩
    ext x
    rw [Subalgebra.mem_comap, ← this]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, e⟩ => hj e ▸ hy⟩
  let tF : ι → F := fun i => ⟨t' i, hSLeF _ (ht'S i)⟩
  let τF : ι → F := fun i => ⟨τ i, hSLeF _ (h2S (hτ i))⟩
  have csum : ∀ (u : ι → F) (s : Finset (ι → Fin p)) (a : (ι → Fin p) → F),
      ((∑ I ∈ s, pMonomial p u I * a I ^ p : F) : Ω) = ∑ I ∈ s, pMonomial p (fun i => (u i : Ω)) I * (a I : Ω) ^ p := fun u s a => by
    simp [pMonomial]
  have cmon : ∀ (u : Fin r → F) (α : Fin r → ℤ), ((∏ i, u i ^ α i : F) : Ω) = ∏ i, (u i : Ω) ^ α i := fun u α => by
    change j _ = _
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ => map_zpow₀ j _ _
  have up : ∀ b : F, IsUnitTimesMonomial (normValuation Ω) S (fun i => t' (σ i)) b → IsUnitTimesMonomial v (S.comap j) (fun i => tF (σ i)) b := by
    rintro b ⟨e, he, h1, α, hb⟩
    exact ⟨⟨e, hSLeF e he⟩, he, h1, α, Subtype.ext (by rw [hb, Subfield.coe_mul, cmon])⟩
  have dw : ∀ (A : Subalgebra κ F) (u : Fin r → F) (b : F), IsUnitTimesMonomial v A u b → IsUnitTimesMonomial (normValuation Ω) (A.map j) (fun i => (u i : Ω)) b := by
    rintro A u b ⟨e, he, h1, α, hb⟩
    exact ⟨e, ⟨e, he, rfl⟩, h1, α, by rw [hb, Subfield.coe_mul, cmon]⟩
  have hmS : (S.comap j).map j = S := by
    ext x; exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, hSLeF x hx⟩, hx, rfl⟩⟩
  have hKF : ∀ x ∈ K, x ∈ F := fun x hx => by
    obtain ⟨g, hg, h, hh, rfl⟩ := (hK x).1 hx; exact div_mem (hSLeF _ (h2S hg)) (hSLeF _ (h2S hh))
  let KF : IntermediateField κ F := (K.comap F.subtype).toIntermediateField fun c => hκK c.2
  have hIF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p tF := fun a ha I => Subtype.ext (hI (fun I => a I) (fun I => (a I).2) (by
    have := congrArg Subtype.val ha; rw [csum] at this; exact this) I)
  have hx0 : ∀ i, tF (σ i) ≠ 0 := fun i => ne_zero_of_isPIndependent hIF _
  obtain ⟨A', t, hfg, hB, hAS, hAK, ht, htt, hun, hpi, hsR, hsK, hmax, hmono, hd⟩ := exists_fg_subalgebra_isPIndependent_spanning p κ F hff v tF τF r σ U
    (S.comap j) ((Algebra.adjoin κ (T₂ : Set Ω)).comap j) ((Algebra.adjoin κ (TB : Set Ω)).comap j) KF hr
    (fun f hf => hv _ hf) (fun f hf h1 => hinv _ hf h1) hIF ht'S
    (fun f hf => by
      obtain ⟨a, ha, e⟩ := hS' _ hf
      exact ⟨fun I => ⟨a I, hSLeF _ (ha I)⟩, ha, Subtype.ext (by rw [csum]; exact e)⟩)
    hσ hU (fun a ha h => hres (fun I => a I) ha (by
      have : normValuation Ω ((_ : F) : Ω) < 1 := h
      rw [csum] at this; exact this))
    (fun i a ha b hb ⟨y, hy, e⟩ => (hpr i a ha b hb ⟨y, hy, congrArg Subtype.val e⟩).imp
      (fun ⟨y, hy, e⟩ => ⟨⟨y, hSLeF y hy⟩, hy, Subtype.ext e⟩) fun ⟨y, hy, e⟩ => ⟨⟨y, hSLeF y hy⟩, hy, Subtype.ext e⟩)
    (fg _ h2S) (fg _ hBS) (fun x hx => Algebra.adjoin_mono (Finset.coe_subset.2 h2B) hx) (fun x hx => hBS hx)
    (fun f => (hK f).trans ⟨fun ⟨g, hg, h, hh, e⟩ => ⟨⟨g, hSLeF _ (h2S hg)⟩, hg, ⟨h, hSLeF _ (h2S hh)⟩, hh, Subtype.ext e⟩,
      fun ⟨g, hg, h, hh, e⟩ => ⟨g, hg, h, hh, congrArg Subtype.val e⟩⟩)
    hτ (exists_pMonomial_expansion_of_pSpansWithin_centerLocalizationSet v _ τF (fun x hx => h2S hx) (by
      rintro _ ⟨g, hg, h, hh, h1, rfl⟩
      obtain ⟨a, ha, e⟩ := hτc ((g : Ω) / h) ⟨g, hg, h, hh, h1, rfl⟩
      have haF : ∀ I, a I ∈ F := fun I => by
        obtain ⟨g, hg, h, hh, -, e⟩ := ha I; rw [e]; exact div_mem (hSLeF _ (h2S hg)) (hSLeF _ (h2S hh))
      refine ⟨fun I => ⟨a I, haF I⟩, fun I => ?_, Subtype.ext (by rw [csum]; exact e)⟩
      obtain ⟨g, hg, h, hh, h1, e⟩ := ha I
      exact ⟨⟨g, hSLeF _ (h2S hg)⟩, hg, ⟨h, hSLeF _ (h2S hh)⟩, hh, h1, Subtype.ext e⟩))
    (fun f hf => by
      have : Algebra.adjoin κ (TB : Set Ω) ≤ (monomialDenominators v (S.comap j) ((Algebra.adjoin κ (T₂ : Set Ω)).comap j) _ hx0).map j :=
        Algebra.adjoin_le fun x hx => by
          obtain ⟨b, hb, mb, hxb⟩ := hBd x hx
          exact ⟨⟨x, hSLeF _ (hBS (Algebra.subset_adjoin hx))⟩, ⟨⟨b, hSLeF _ (h2S hb)⟩, hb, up _ mb, hxb⟩, rfl⟩
      obtain ⟨y, hy, e⟩ := this hf
      exact hj e ▸ hy)
    (fun i => by
      obtain ⟨g, hg, z, hz, e⟩ := hden i
      have hg' := Algebra.subset_adjoin (R := κ) (Finset.mem_coe.2 hg)
      exact ⟨⟨g, hSLeF _ (hBS hg')⟩, le_centerLocalization (v := v) ((Algebra.adjoin κ (TB : Set Ω)).comap j) hg', ⟨z, hSLeF z hz⟩, hz,
        Subtype.ext (by simpa [tF] using e)⟩)
  obtain ⟨T', hT'⟩ := hfg
  have hA' : Algebra.adjoin κ ((T'.image j : Finset Ω) : Set Ω) = A'.map j := by rw [← hT', AlgHom.map_adjoin, Finset.coe_image]
  have hRS : Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators.centerLocalization v A' ≤ S.comap j := centerLocalization_le (v := v) (S := S.comap j) (fun f hf h1 => hinv (f : Ω) hf h1) hAS
  refine ⟨T'.image j, (Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators.centerLocalization v A').map j, fun i => t i, ?_, fun f hf => ?_, ?_, fun f hf => ?_, fun i => ⟨t i, le_centerLocalization _ (ht i), rfl⟩,
    fun i => ?_, fun i => ?_, ?_, fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [hA']; ext x
    constructor
    · rintro ⟨_, ⟨g, hg, h, hh, h1, rfl⟩, rfl⟩
      exact ⟨g, ⟨g, hg, rfl⟩, h, ⟨h, hh, rfl⟩, h1, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, h1, rfl⟩
      exact ⟨g / h, ⟨g, hg, h, hh, h1, rfl⟩, rfl⟩
  · have hf' := Algebra.subset_adjoin (R := κ) (Finset.mem_coe.2 hf)
    rw [hA']; exact ⟨⟨f, hSLeF _ (hBS hf')⟩, hB hf', rfl⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hRS hy
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hf
    exact hAK y (hT' ▸ Algebra.subset_adjoin hy)
  · obtain ⟨z, hz, e⟩ := htt i
    exact ⟨z, hz, by simpa [tF] using congrArg Subtype.val e⟩
  · obtain ⟨e, he, h1, e'⟩ := hun i
    exact ⟨e, he, h1, congrArg Subtype.val e'⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, e⟩ := hsR y hy
    exact ⟨fun I => a I, fun I => ⟨a I, ha I, rfl⟩, by rw [← csum, ← e]; rfl⟩
  · obtain ⟨a, ha, e⟩ := hsK ⟨f, hKF f hf⟩ hf
    have e' : f = ∑ I, pMonomial p (fun i => (t i : Ω)) I * (a I : Ω) ^ p := by rw [← csum, ← e]
    refine ⟨fun I => a I, ⟨ha, e'⟩, fun b ⟨hb, eb⟩ => ?_⟩
    have := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.eq_of_sum_pMonomial_mul_pow_eq_of_isPIndependent hpi (fun I => ⟨b I, hKF _ (hb I)⟩) a (Subtype.ext (by rw [csum, csum, ← e']; exact eb.symm))
    exact funext fun I => congrArg Subtype.val (congrFun this I)
  · rintro _ ⟨y, hy, rfl⟩ h1
    obtain ⟨a, ha, e⟩ := hmax y hy h1
    exact ⟨fun i => a i, fun i => ⟨a i, ha i, rfl⟩, by rw [e, map_sum]; rfl⟩
  · rintro _ ⟨y, hy, rfl⟩ hm
    exact dw _ _ y (hmono y hy (up y hm))
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨b, hb, mb, hyb⟩ := hd y hy
    have := dw _ _ b mb
    rw [hmS] at this
    exact ⟨b, hb, this, hyb⟩

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
