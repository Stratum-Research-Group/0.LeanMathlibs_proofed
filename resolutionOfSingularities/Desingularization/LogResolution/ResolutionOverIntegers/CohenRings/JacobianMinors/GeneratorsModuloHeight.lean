import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.CotangentClass
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
namespace CotangentIndependence

open IsLocalRing

universe u

theorem exists_notMem_forall_mul_mem {A : Type u} [CommRing A] [IsNoetherianRing A] (Q : Ideal A) [Q.IsPrime] (J : Ideal A)
    (h : ∀ q ∈ Q, ∃ g ∉ Q, g * q ∈ J) : ∃ g ∉ Q, ∀ q ∈ Q, g * q ∈ J := by
  classical
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian Q : Q.FG)
  have h' : ∀ f : A, ∃ g : A, f ∈ Q → g ∉ Q ∧ g * f ∈ J := by
    intro f
    by_cases hf : f ∈ Q
    · obtain ⟨g, hg, hgJ⟩ := h f hf; exact ⟨g, fun _ => ⟨hg, hgJ⟩⟩
    · exact ⟨1, fun h => absurd h hf⟩
  choose gf hgf using h'
  have hFQ : ∀ f ∈ F, f ∈ Q := fun f hf => hF ▸ Submodule.subset_span hf
  refine ⟨∏ f ∈ F, gf f, fun hmem => ?_, ?_⟩
  · have : (∏ f ∈ F, gf f) ∈ Q.primeCompl :=
      Q.primeCompl.prod_mem fun f hf => (hgf f (hFQ f hf)).1
    exact this hmem
  · have hle : Q ≤ Submodule.comap (LinearMap.mulLeft A (∏ f ∈ F, gf f)) J := by
      rw [← hF]
      refine Submodule.span_le.2 fun f hf => ?_
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem gf hf
      rw [hr, mul_comm (gf f) r, mul_assoc]
      exact J.mul_mem_left _ (hgf f (hFQ f hf)).2
    intro q hq
    have := hle hq
    simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply] using this

theorem isRegularLocalRing_localization_atPrime_bot {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B] :
    IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal B)) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot, Submodule.spanFinrank_bot]
  exact_mod_cast ringKrullDim_nonneg_of_nontrivial

theorem exists_notMem_generators_modulo_card_le_height {Λ : Type u} [CommRing Λ] (hJ : CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType Λ) {A : Type u} [CommRing A] [IsNoetherianRing A]
    [Algebra Λ A] [Algebra.FiniteType Λ A] (Q : Ideal A) [Q.IsPrime] :
    ∃ g ∉ Q, ∀ Q' : Ideal A, Q'.IsPrime → Q ≤ Q' → g ∉ Q' →
      ∃ (b : ℕ) (w : Fin b → A), (∀ i, w i ∈ Q') ∧ (b : ℕ∞) ≤ (Q'.map (Ideal.Quotient.mk Q)).height ∧
        ∀ q ∈ Q', ∃ h ∉ Q', h * q ∈ Ideal.span (Set.range w) ⊔ Q := by
  classical
  let _ : Algebra.FiniteType Λ (A ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Λ Q) (Ideal.Quotient.mkₐ_surjective Λ Q)
  have hU := hJ (A ⧸ Q)
  let x0 : PrimeSpectrum (A ⧸ Q) := ⟨⊥, Ideal.isPrime_bot⟩
  have hx0 : x0 ∈ {Q : PrimeSpectrum (A ⧸ Q) | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)} :=
    isRegularLocalRing_localization_atPrime_bot
  obtain ⟨V, ⟨f, rfl⟩, hfx, hVU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A ⧸ Q)).exists_subset_of_mem_open hx0 hU
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  have hgQ : g ∉ Q := by
    intro hg
    apply (PrimeSpectrum.mem_basicOpen _ _).1 hfx
    change Ideal.Quotient.mk Q g ∈ (⊥ : Ideal (A ⧸ Q))
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]; exact hg
  refine ⟨g, hgQ, fun Q' hQ' hle hgQ' => ?_⟩
  have hcm : Ideal.comap (Ideal.Quotient.mk Q) (Q'.map (Ideal.Quotient.mk Q)) = Q' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact sup_eq_left.2 hle
  have hP : (Q'.map (Ideal.Quotient.mk Q)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  let x : PrimeSpectrum (A ⧸ Q) := ⟨Q'.map (Ideal.Quotient.mk Q), hP⟩
  have hxV : x ∈ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk Q g) : Set (PrimeSpectrum (A ⧸ Q))) := by
    intro hm
    apply hgQ'
    rw [← hcm]; exact hm
  have hreg : IsRegularLocalRing (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q))) := hVU hxV
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q)))).fg_of_isNoetherianRing
  have hdim : ((s.card : ℕ) : ℕ∞) ≤ (Q'.map (Ideal.Quotient.mk Q)).height := by
    have h1 := hreg.spanFinrank_maximalIdeal
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q'.map (Ideal.Quotient.mk Q))] at h1
    rw [hs]; exact_mod_cast h1.le
  choose xu hxu using fun σ : Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q)) =>
    IsLocalization.mk'_surjective (Q'.map (Ideal.Quotient.mk Q)).primeCompl σ
  choose lift hlift using (Ideal.Quotient.mk_surjective (I := Q))
  have hxu' : ∀ σ, IsLocalization.mk' (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q))) (xu σ).1 (xu σ).2 = σ :=
    fun σ => hxu σ
  have hxP : ∀ σ ∈ s, (xu σ).1 ∈ Q'.map (Ideal.Quotient.mk Q) := by
    intro σ hσ
    have hm : σ ∈ maximalIdeal (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q))) :=
      hspan ▸ Submodule.subset_span hσ
    have e := IsLocalization.mk'_spec (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q))) (xu σ).1 (xu σ).2
    rw [hxu' σ] at e
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q)))
      (Q'.map (Ideal.Quotient.mk Q)), ← e]
    exact Ideal.mul_mem_right _ _ hm
  let w : Fin s.card → A := fun i => lift (xu (s.equivFin.symm i)).1
  have hw : ∀ i, Ideal.Quotient.mk Q (w i) = (xu (s.equivFin.symm i)).1 := fun i => hlift _
  refine ⟨s.card, w, fun i => ?_, hdim, fun q hq => ?_⟩
  · rw [← hcm, Ideal.mem_comap, hw]; exact hxP _ (s.equivFin.symm i).2
  · have hJ : Ideal.span (s : Set (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q)))) ≤
        (Ideal.span (Set.range fun i => Ideal.Quotient.mk Q (w i))).map (algebraMap (A ⧸ Q) _) := by
      refine Ideal.span_le.2 fun σ hσ => ?_
      rw [SetLike.mem_coe, ← hxu' σ, IsLocalization.mk'_eq_mul_mk'_one]
      refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨s.equivFin ⟨σ, hσ⟩, ?_⟩))
      show Ideal.Quotient.mk Q (w _) = _
      rw [hw]; simp
    have hq1 : algebraMap (A ⧸ Q) (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q))) (Ideal.Quotient.mk Q q) ∈
        (Ideal.span (Set.range fun i => Ideal.Quotient.mk Q (w i))).map (algebraMap (A ⧸ Q) _) := by
      apply hJ
      rw [show Ideal.span (s : Set (Localization.AtPrime (Q'.map (Ideal.Quotient.mk Q)))) = _ from hspan]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (Q'.map (Ideal.Quotient.mk Q)) _).2
        (Ideal.mem_map_of_mem _ hq)
    obtain ⟨⟨y, u⟩, hy⟩ := (IsLocalization.mem_map_algebraMap_iff (Q'.map (Ideal.Quotient.mk Q)).primeCompl _).1 hq1
    rw [← map_mul, IsLocalization.eq_iff_exists (Q'.map (Ideal.Quotient.mk Q)).primeCompl] at hy
    obtain ⟨c, hc⟩ := hy
    have hcu : (c : A ⧸ Q) * u ∈ (Q'.map (Ideal.Quotient.mk Q)).primeCompl := Submonoid.mul_mem _ c.2 u.2
    refine ⟨lift (c * u), fun hm => hcu ?_, ?_⟩
    · rw [← hlift (c * u)]; exact Ideal.mem_map_of_mem _ hm
    · have h2 : Ideal.Quotient.mk Q (lift (c * u) * q) ∈ (Ideal.span (Set.range w)).map (Ideal.Quotient.mk Q) := by
        rw [Ideal.map_span, ← Set.range_comp, map_mul, hlift]
        have : (c : A ⧸ Q) * u * Ideal.Quotient.mk Q q = c * y := by rw [← hc]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ y.2
      rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h2
      exact h2

end CotangentIndependence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
