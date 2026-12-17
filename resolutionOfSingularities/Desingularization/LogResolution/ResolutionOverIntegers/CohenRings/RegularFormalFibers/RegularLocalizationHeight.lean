import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
namespace NagataCriterion

theorem ringKrullDim_quotient_add_height_le {R : Type*} [CommRing R] (p : Ideal R) [hp : p.IsPrime] :
    ringKrullDim (R ⧸ p) + (p.height : WithBot ℕ∞) ≤ ringKrullDim R := by
  let x : PrimeSpectrum R := ⟨p, hp⟩
  have : Nonempty (PrimeSpectrum R) := ⟨x⟩
  have h1 : ringKrullDim (R ⧸ p) ≤ (Order.coheight x : WithBot ℕ∞) := by
    rw [Order.coheight_eq_krullDim_Ici]
    refine Order.krullDim_le_of_strictMono
      (fun q : PrimeSpectrum (R ⧸ p) => (⟨⟨q.asIdeal.comap (Ideal.Quotient.mk p), inferInstance⟩, ?_⟩ :
        Set.Ici x)) ?_
    · show p ≤ q.asIdeal.comap (Ideal.Quotient.mk p)
      intro a ha
      simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    · refine Monotone.strictMono_of_injective (fun a b hab => ?_) (fun a b hab => ?_)
      · exact Ideal.comap_mono (f := Ideal.Quotient.mk p) hab
      · have := congrArg (fun z : Set.Ici x => z.1.asIdeal) hab
        exact PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective this)
  have h2 : (p.height : WithBot ℕ∞) = (Order.height x : WithBot ℕ∞) := by
    rw [show p = x.asIdeal from rfl, PrimeSpectrum.height_eq_orderHeight]
  have h3 : ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.2 (le_iSup (fun a => Order.height a + Order.coheight a) x)
  calc ringKrullDim (R ⧸ p) + (p.height : WithBot ℕ∞)
      ≤ (Order.coheight x : WithBot ℕ∞) + (Order.height x : WithBot ℕ∞) := by
        rw [h2]; exact add_le_add h1 le_rfl
    _ = ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) := by
        rw [add_comm]; rfl
    _ ≤ ringKrullDim R := h3

theorem isRegularLocalRing_localization_of_le {A : Type*} [CommRing A] (Q Q' : Ideal A) [Q.IsPrime] [Q'.IsPrime] (hle : Q ≤ Q')
    (h : IsRegularLocalRing (Localization.AtPrime Q')) : IsRegularLocalRing (Localization.AtPrime Q) := by
  let B := Localization.AtPrime Q'
  have hdisj : Disjoint (Q'.primeCompl : Set A) (Q : Set A) := by
    rw [Set.disjoint_left]
    intro a ha haQ
    exact ha (hle haQ)
  let q : Ideal B := Q.map (algebraMap A B)
  have : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint Q'.primeCompl B Q inferInstance hdisj
  have hreg : IsRegularLocalRing (Localization.AtPrime q) := RegularLocalization.localizationAtPrimeIsRegular.{_} B q
  have hcomap : q.comap (algebraMap A B) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint Q'.primeCompl B inferInstance hdisj
  have : IsLocalization.AtPrime (Localization.AtPrime q) Q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := Q'.primeCompl)
      (S := B) (Localization.AtPrime q) q
    exact hcomap.symm
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime q) (Localization.AtPrime Q)).toRingEquiv

theorem exists_finset_card_le_spanFinrank_mul_mem_span {A : Type*} [CommRing A] [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] :
    ∃ (s : Finset A) (f : A), (↑s : Set A) ⊆ P ∧ f ∉ P ∧
      s.card ≤ (maximalIdeal (Localization.AtPrime P)).spanFinrank ∧ ∀ a ∈ P, f * a ∈ Ideal.span (s : Set A) := by
  classical
  let L := Localization.AtPrime P
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  have hfg : (maximalIdeal L).FG := IsNoetherian.noetherian _
  obtain ⟨t, ht_card, ht_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  choose num hnum using fun z : L => IsLocalization.surj P.primeCompl z
  let s : Finset A := t.image (fun z => (num z).1)
  have hsP : (↑s : Set A) ⊆ P := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    have hzm : z ∈ maximalIdeal L := ht_span ▸ Submodule.subset_span hz
    rw [SetLike.mem_coe, ← IsLocalization.AtPrime.to_map_mem_maximal_iff L P, ← hnum z]
    exact Ideal.mul_mem_right _ _ hzm
  have hloc : ∀ a ∈ P, ∃ c : A, c ∉ P ∧ c * a ∈ Ideal.span (s : Set A) := by
    intro a ha
    have h1 : algebraMap A L a ∈ maximalIdeal L :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L P a).2 ha
    have h2 : maximalIdeal L ≤ (Ideal.span (s : Set A)).map (algebraMap A L) := by
      rw [← ht_span, Submodule.span_le]
      intro z hz
      have hu : IsUnit (algebraMap A L ((num z).2 : A)) := IsLocalization.map_units L (num z).2
      have hm : algebraMap A L (num z).1 ∈ (Ideal.span (s : Set A)).map (algebraMap A L) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_image.2 ⟨z, hz, rfl⟩))
      have : z = algebraMap A L (num z).1 * ↑hu.unit⁻¹ := by
        rw [← hnum z, mul_assoc, IsUnit.mul_val_inv, mul_one]
      rw [SetLike.mem_coe, this]
      exact Ideal.mul_mem_right _ _ hm
    obtain ⟨x, hx⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl L).1 (h2 h1)
    rw [← map_mul] at hx
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hx
    refine ⟨c * x.2, fun hm => ?_, ?_⟩
    · rcases (inferInstance : P.IsPrime).mem_or_mem hm with h | h
      · exact c.2 h
      · exact x.2.2 h
    · have : c * x.2 * a = c * (a * x.2) := by ring
      rw [this, hc]
      exact Ideal.mul_mem_left _ _ x.1.2
  choose! tt htt using hloc
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian P : P.FG)
  have hGP : ∀ x ∈ G, x ∈ P := fun x hx => hG ▸ Submodule.subset_span hx
  let f := ∏ a ∈ G, tt a
  refine ⟨s, f, hsP, ?_, Finset.card_image_le.trans ht_card.le, ?_⟩
  · intro hm
    obtain ⟨a, ha, hm'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := inferInstance)).1 hm
    exact (htt a (hGP a ha)).1 hm'
  · intro b hb
    rw [← hG] at hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      have : f * x = (∏ a ∈ G.erase x, tt a) * (tt x * x) := by
        show (∏ a ∈ G, tt a) * x = _
        rw [← Finset.mul_prod_erase G tt hx]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (htt x (hGP x hx)).2
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

end NagataCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
