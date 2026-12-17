import Foliation.Curves.GaloisCharts.PointsOverFields

namespace Foliation.Curves.GaloisCharts

open AlgebraicGeometry CategoryTheory Statement CompleteModels GaloisCharts

universe u

theorem eq_closedPoint_of_spec_field {F : Type u} [Field F] (p : Spec (.of F)) :
    p = IsLocalRing.closedPoint (CommRingCat.of F) := by
  have := p.isPrime
  have := (IsLocalRing.closedPoint (CommRingCat.of F)).isPrime
  exact PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)

theorem gluedCompleteModelUniversallyClosed : GluedCompleteModelUniversallyClosed.{u} := by
  intro k K _ _ _ s A hA W _ ι pW φ hg
  have hg' := hg
  obtain ⟨hoi, hcov, hsame, hk, hlft, hqc, hsep, hpt, hε⟩ := hg'
  refine UniversallyClosed.of_valuativeCriterion pW ?_
  intro S
  obtain ⟨O, ρ, hO, hρ, hloc, hch⟩ := exists_localRing_hom_of_morphism_from_spec_field hg S.i₁

  have hrange : ∀ j (y : Spec (.of (A j))), ι j y = S.i₁ (IsLocalRing.closedPoint (CommRingCat.of S.K)) →
      Set.range S.i₁ ⊆ Set.range (ι j) := by
    rintro j y hy _ ⟨p, rfl⟩
    exact ⟨y, by rw [hy, ← eq_closedPoint_of_spec_field p]⟩
  have hfac : ∀ j (y : Spec (.of (A j))), ι j y = S.i₁ (IsLocalRing.closedPoint (CommRingCat.of S.K)) →
      ∃ h : A j →+* S.K, Spec.map (CommRingCat.ofHom h) ≫ ι j = S.i₁ := by
    intro j y hy
    have := hoi j
    refine ⟨(Spec.preimage (IsOpenImmersion.lift (ι j) S.i₁ (hrange j y hy))).hom, ?_⟩
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

  have hsq : ∀ j (h : A j →+* S.K), Spec.map (CommRingCat.ofHom h) ≫ ι j = S.i₁ → ∀ c : k,
      h (algebraMap k (A j) c) = algebraMap S.R S.K ((Spec.preimage S.i₂).hom c) := by
    intro j h hh c
    have e := S.commSq.w
    rw [← hh, Category.assoc, hk j, ← Spec.map_comp] at e
    rw [← Spec.map_preimage S.i₂, ← Spec.map_comp] at e
    have e2 := congrArg (fun F => F.hom c) (Spec.map_injective e)
    simpa using e2
  have hinj : Function.Injective (algebraMap S.R S.K) := IsFractionRing.injective S.R S.K
  obtain ⟨j0, y0, hy0⟩ := hcov (S.i₁ (IsLocalRing.closedPoint (CommRingCat.of S.K)))
  obtain ⟨h0, hh0⟩ := hfac j0 y0 hy0
  have hkR : ∀ c : k, ρ (algebraMap k O c) ∈ valuationSubringOfValuationRing S.R S.K := by
    intro c
    obtain ⟨hc, hρc⟩ := hch j0 h0 hh0 (algebraMap k (A j0) c)
    have : algebraMap k O c = ⟨(algebraMap k (A j0) c : K), hc⟩ := Subtype.ext rfl
    rw [this, hρc, hsq j0 h0 hh0 c]
    exact ⟨_, rfl⟩
  obtain ⟨j', P, hP, hPO, hρR⟩ := exists_piece_map_mem_valuationSubring_of_isCompleteModel k A hA O hO ρ hρ (valuationSubringOfValuationRing S.R S.K) hkR
  let y' : Spec (.of (A j')) := (⟨P, hP⟩ : PrimeSpectrum (A j'))
  have hy' : ι j' y' = S.i₁ (IsLocalRing.closedPoint (CommRingCat.of S.K)) := by
    rw [← hy0]
    exact hsame j' j0 y' y0 (hPO.trans (hloc j0 y0 hy0).symm)
  obtain ⟨h2, hh2⟩ := hfac j' y' hy'
  have h2R : ∀ a : A j', h2 a ∈ (algebraMap S.R S.K).range := by
    intro a
    obtain ⟨ha, hρa⟩ := hch j' h2 hh2 a
    obtain ⟨ha', hR⟩ := hρR a
    rw [← hρa]
    exact hR
  let eR := RingEquiv.ofBijective (algebraMap S.R S.K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let h2' : A j' →+* S.R := eR.symm.toRingHom.comp (h2.codRestrict _ h2R)
  have halg : ∀ a, algebraMap S.R S.K (h2' a) = h2 a := fun a =>
    congrArg Subtype.val (eR.apply_symm_apply _)
  refine ⟨⟨⟨Spec.map (CommRingCat.ofHom h2') ≫ ι j', ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, ← Spec.map_comp, ← hh2]
    congr 2
    ext a
    exact halg a
  · rw [Category.assoc, hk j', ← Spec.map_comp, ← Spec.map_preimage S.i₂]
    congr 1
    ext c
    apply hinj
    change algebraMap S.R S.K (h2' (algebraMap k (A j') c)) = _
    rw [halg, hsq j' h2 hh2 c]

end Foliation.Curves.GaloisCharts
