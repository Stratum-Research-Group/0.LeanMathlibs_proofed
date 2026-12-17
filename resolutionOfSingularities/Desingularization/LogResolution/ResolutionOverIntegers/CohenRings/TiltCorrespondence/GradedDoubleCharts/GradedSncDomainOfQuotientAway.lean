import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocalizationAtPrimeAwayQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ResidueToQuotientSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.RegularSystemOfParametersComparison
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ComponentCoactionResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentComponentRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.PrimitiveIdempotentModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentComponentsModP
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DomainOfConnectedLocallyDomain
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX IsSncAtPrime LocalizedQuotientRing toLocalizedQuotient IdempotentComponentModP idempotentComponentMk)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction (QuotientAway toQuotientAway)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded

universe u

theorem map_weightedHomogeneousComponent {Λ κ : Type*} [CommRing Λ] [CommRing κ] (red : Λ →+* κ) {σ M : Type*} [AddCommMonoid M]
    (w : σ → M) (l : M) (y : MvPolynomial σ Λ) :
    MvPolynomial.map red (MvPolynomial.weightedHomogeneousComponent w l y) =
      MvPolynomial.weightedHomogeneousComponent w l (MvPolynomial.map red y) := by
  classical
  ext d
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_weightedHomogeneousComponent,
    MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_map]
  split_ifs <;> simp

set_option maxHeartbeats 3000000 in
theorem exists_gradedDomain_isSncAtPrime_of_quotientAway_equiv {κ : Type u} [CommRing κ] [IsNoetherianRing κ] (p : ℕ) (hpk : ((p : ℕ) : κ) = 0)
    {n r N c : ℕ} (w : Fin r ⊕ Fin N → (Fin n → ℤ)) (fb : Fin c → PresentationRing κ r N) (dd xa : PresentationRing κ r N)
    {A : Type u} [CommRing A] (gA : A) (eQ : QuotientAway fb dd ⧸ Ideal.span {toQuotientAway fb dd xa} ≃+* A ⧸ Ideal.span {gA})
    (hf : ∀ i, ∃ e', MvPolynomial.IsWeightedHomogeneous w (fb i) e')
    (hdd0 : MvPolynomial.IsWeightedHomogeneous w dd 0) (α : Fin r → ℕ)
    (hxaX : xa = ∏ i, (MvPolynomial.X (Sum.inl i) : PresentationRing κ r N) ^ α i)
    (hconn : ∀ e' : A, (∃ k' : ℕ, (e' ^ 2 - e') ^ k' ∈ Ideal.span {gA}) →
      (∃ k' : ℕ, e' ^ k' ∈ Ideal.span {gA}) ∨ (∃ k' : ℕ, (1 - e') ^ k' ∈ Ideal.span {gA}))
    (hnu : ¬ IsUnit gA)
    (hregC : ∀ (𝔓 : Ideal (PresentationRing κ r N)) [𝔓.IsPrime], (∀ k', fb k' ∈ 𝔓) → dd ∉ 𝔓 →
      IsRegularLocalRing (Localization.AtPrime 𝔓 ⧸
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange (fun k' => algebraMap _ (Localization.AtPrime 𝔓) (fb k'))))
    (hbd : ∀ (𝔓 : Ideal (PresentationRing κ r N)) [𝔓.IsPrime], (∀ k', fb k' ∈ 𝔓) → dd ∉ 𝔓 → ∀ (s : ℕ) (ι : Fin s → Fin r),
      Function.Injective ι → 0 < s → (∀ l, (MvPolynomial.X (Sum.inl (ι l)) : PresentationRing κ r N) ∈ 𝔓) →
      ∃ _ : IsLocalRing (Localization.AtPrime 𝔓 ⧸
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange (fun k' => algebraMap _ (Localization.AtPrime 𝔓) (fb k'))),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun l => Ideal.Quotient.mk
          (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange (fun k' => algebraMap _ (Localization.AtPrime 𝔓) (fb k')))
          (algebraMap _ (Localization.AtPrime 𝔓) (MvPolynomial.X (Sum.inl (ι l)) : PresentationRing κ r N)))) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra κ D) (𝒟 : (Fin n → ℤ) → Submodule κ D)
      (_ : GradedAlgebra 𝒟) (θ : PresentationRing κ r N →+* D)
      (F1 : QuotientAway fb dd ⧸ Ideal.span {toQuotientAway fb dd xa} ≃+* D ⧸ Ideal.span {θ xa}),
      Algebra.FiniteType κ D ∧
      (∀ (e' : Fin n → ℤ) (y : PresentationRing κ r N), MvPolynomial.IsWeightedHomogeneous w y e' → θ y ∈ 𝒟 e') ∧
      (∀ a : κ, θ (MvPolynomial.C a) = algebraMap κ D a) ∧ θ xa ≠ 0 ∧ ¬ IsUnit (θ xa) ∧
      (∀ (Q : Ideal D) [Q.IsPrime], IsSncAtPrime Q (θ xa)) ∧
      (∀ y, F1 (Ideal.Quotient.mk _ (toQuotientAway fb dd y)) = Ideal.Quotient.mk _ (θ y)) := by
  classical
  have hp0 : ((p : ℕ) : LocalizedQuotientRing fb dd) = 0 := by
    have : ((p : ℕ) : PresentationRing κ r N) = 0 := by
      rw [← map_natCast (MvPolynomial.C : κ →+* PresentationRing κ r N), hpk, map_zero]
    rw [← map_natCast (toQuotientAway fb dd), this, map_zero]
  have hJx : Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd), toQuotientAway fb dd xa} = Ideal.span {toQuotientAway fb dd xa} := by
    rw [hp0]; exact Ideal.span_insert_zero
  have hiff : ∀ y : LocalizedQuotientRing fb dd, y ∈ Ideal.span {toQuotientAway fb dd xa} ↔ eQ (Ideal.Quotient.mk _ y) = 0 := fun y => by
    rw [map_eq_zero_iff eQ eQ.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hiffA : ∀ b : A, b ∈ Ideal.span {gA} ↔ (Ideal.Quotient.mk (Ideal.span {gA}) b) = 0 := fun b =>
    Ideal.Quotient.eq_zero_iff_mem.symm
  have hconnS : ∀ s' : LocalizedQuotientRing fb dd, s' ^ 2 - s' ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd), toQuotientAway fb dd xa} →
      (∃ m' : ℕ, s' ^ m' ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd), toQuotientAway fb dd xa}) ∨
      (∃ m' : ℕ, (1 - s') ^ m' ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd), toQuotientAway fb dd xa}) := by
    rw [hJx]
    intro s' hs'
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eQ (Ideal.Quotient.mk _ s'))
    have h1 : Ideal.Quotient.mk (Ideal.span {gA}) (a ^ 2 - a) = eQ (Ideal.Quotient.mk _ (s' ^ 2 - s')) := by
      simp only [RingEquiv.map_sub, RingHom.map_sub, map_pow, ha]
    have h2 : a ^ 2 - a ∈ Ideal.span {gA} := (hiffA _).2 (h1.trans ((hiff _).1 hs'))
    rcases hconn a ⟨1, by simpa using h2⟩ with ⟨m', hm⟩ | ⟨m', hm⟩
    · left
      refine ⟨m', (hiff _).2 ?_⟩
      have : eQ (Ideal.Quotient.mk _ (s' ^ m')) = Ideal.Quotient.mk (Ideal.span {gA}) (a ^ m') := by
        simp only [map_pow, ha]
      rw [this]; exact (hiffA _).1 hm
    · right
      refine ⟨m', (hiff _).2 ?_⟩
      have : eQ (Ideal.Quotient.mk _ ((1 - s') ^ m')) = Ideal.Quotient.mk (Ideal.span {gA}) ((1 - a) ^ m') := by
        simp only [map_pow, RingEquiv.map_sub, RingHom.map_sub, map_one, ha]
      rw [this]; exact (hiffA _).1 hm
  obtain ⟨ε, hε2, hε1, hcut⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.existsPrimitiveIdempotentModIdeal (LocalizedQuotientRing fb dd) (Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd)})
    (Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd), toQuotientAway fb dd xa}) (Ideal.span_mono (by simp)) hconnS
  have hspan : Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd), 1 - ε} = Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd)} ⊔
      Ideal.span {1 - ε} := by
    rw [← Ideal.span_union]; rfl
  have hidem : ∀ e' : IdempotentComponentModP fb dd p ε, IsIdempotentElem e' → e' = 0 ∨ e' = 1 := by
    intro e' he
    obtain ⟨s', rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_surjective fb dd p ε e'
    have h0 : idempotentComponentMk fb dd p ε (s' ^ 2 - s') = 0 := by
      let q := idempotentComponentMk fb dd p ε
      calc
        q (s' ^ 2 - s') = q (s' ^ 2) - q s' := map_sub q _ _
        _ = 0 := by rw [q.map_pow, sq, he.eq, sub_self]
    rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_eq_zero_iff, hspan] at h0
    rcases hcut s' h0 with h3 | h3
    · left; rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_eq_zero_iff, hspan]; exact h3
    · right
      have h' : idempotentComponentMk fb dd p ε (1 - s') = 0 := by rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_eq_zero_iff, hspan]; exact h3
      let q := idempotentComponentMk fb dd p ε
      have hq : q (1 - s') = q 1 - q s' := map_sub q 1 s'
      rw [h', q.map_one] at hq
      exact (sub_eq_zero.mp hq.symm).symm
  obtain ⟨θκ, hθκ⟩ : ∃ θκ : PresentationRing κ r N →+* IdempotentComponentModP fb dd p ε, θκ = (idempotentComponentMk fb dd p ε).comp (toQuotientAway fb dd) := ⟨_, rfl⟩
  have hθ : ∀ y, θκ y = idempotentComponentMk fb dd p ε (toQuotientAway fb dd y) := fun y => by rw [hθκ]; rfl
  obtain ⟨x, hxdef⟩ : ∃ x : Fin r → IdempotentComponentModP fb dd p ε, x = fun i => θκ (MvPolynomial.X (Sum.inl i)) := ⟨_, rfl⟩
  have hxprod : ∏ i, x i ^ α i = θκ xa := by
    rw [hxaX, map_prod, hxdef]; simp only [map_pow]
  have hker1 : Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd), 1 - ε} ≤ Ideal.span {toQuotientAway fb dd xa} := by
    rw [Ideal.span_le]
    rintro y (rfl | hy)
    · rw [hp0]; exact Ideal.zero_mem _
    · rw [Set.mem_singleton_iff.1 hy, ← hJx]; exact hε1
  have hnuD : ¬ IsUnit (θκ xa) := by
    rintro ⟨u, hu⟩
    obtain ⟨s', hs'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_surjective fb dd p ε (↑u⁻¹)
    have h1 : idempotentComponentMk fb dd p ε (toQuotientAway fb dd xa * s' - 1) = 0 := by
      let q := idempotentComponentMk fb dd p ε
      have hq : q (toQuotientAway fb dd xa * s' - 1) = q (toQuotientAway fb dd xa * s') - q 1 :=
        map_sub q _ _
      rw [hq, q.map_mul, q.map_one, hs']
      have : idempotentComponentMk fb dd p ε (toQuotientAway fb dd xa) = ↑u := by rw [← hθ]; exact hu.symm
      rw [this, Units.mul_inv, sub_self]
    rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_eq_zero_iff] at h1
    have h2 : (1 : LocalizedQuotientRing fb dd) ∈ Ideal.span {toQuotientAway fb dd xa} := by
      have hX' : toQuotientAway fb dd xa * s' ∈ Ideal.span {toQuotientAway fb dd xa} :=
        Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      have : (1 : LocalizedQuotientRing fb dd) = toQuotientAway fb dd xa * s' - (toQuotientAway fb dd xa * s' - 1) := by ring
      rw [this]; exact Ideal.sub_mem _ hX' (hker1 h1)
    have h3 := (hiff 1).1 h2
    rw [map_one, map_one] at h3
    have h4 : (1 : A) ∈ Ideal.span {gA} := by
      rw [hiffA, map_one]; exact h3
    exact hnu (Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 h4))
  have _ : Nontrivial (IdempotentComponentModP fb dd p ε) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hnuD (isUnit_of_subsingleton _)
  have _ : IsNoetherianRing (IdempotentComponentModP fb dd p ε) := by unfold IdempotentComponentModP; infer_instance
  have hfmem : ∀ (Q : Ideal (IdempotentComponentModP fb dd p ε)) [Q.IsPrime] (k' : Fin c),
      fb k' ∈ ((Q.comap (idempotentComponentMk fb dd p ε)).comap (toAwayQuotient (Ideal.span (Set.range fb)) dd)) := by
    intro Q _ k'
    rw [Ideal.mem_comap, Ideal.mem_comap]
    have : toAwayQuotient (Ideal.span (Set.range fb)) dd (fb k') = 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction.toQuotientAway_apply_relation fb dd k'
    rw [this, map_zero]; exact Q.zero_mem
  have hddmem : ∀ (Q : Ideal (IdempotentComponentModP fb dd p ε)) [Q.IsPrime],
      dd ∉ ((Q.comap (idempotentComponentMk fb dd p ε)).comap (toAwayQuotient (Ideal.span (Set.range fb)) dd)) := by
    intro Q hQ h3
    have hdS : IsUnit (toAwayQuotient (Ideal.span (Set.range fb)) dd dd) :=
      IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk (Ideal.span (Set.range fb)) dd)
    exact (Ideal.comap_isPrime (idempotentComponentMk fb dd p ε) Q).ne_top (Ideal.eq_top_of_isUnit_mem _ h3 hdS)
  have hloc : ∀ (Q : Ideal (IdempotentComponentModP fb dd p ε)) [Q.IsPrime],
      ∃ Ψ : Localization.AtPrime Q ≃+*
        (Localization.AtPrime ((Q.comap (idempotentComponentMk fb dd p ε)).comap (toAwayQuotient (Ideal.span (Set.range fb)) dd)) ⧸
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange (fun k' => algebraMap _
            (Localization.AtPrime ((Q.comap (idempotentComponentMk fb dd p ε)).comap (toAwayQuotient (Ideal.span (Set.range fb)) dd)))
            (fb k'))),
        ∀ y, Ψ (algebraMap _ _ (θκ y)) = Ideal.Quotient.mk _ (algebraMap _ _ y) := by
    intro Q _
    have hεQ : ε ∉ Q.comap (idempotentComponentMk fb dd p ε) := by
      intro h3
      have h4 : 1 - ε ∈ Q.comap (idempotentComponentMk fb dd p ε) := by
        rw [Ideal.mem_comap, (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_eq_zero_iff fb dd p ε _).2 (Ideal.subset_span (by simp))]
        exact Q.zero_mem
      have h5 := Ideal.add_mem _ h3 h4
      rw [add_sub_cancel] at h5
      exact (Ideal.comap_isPrime (idempotentComponentMk fb dd p ε) Q).ne_top ((Ideal.eq_top_iff_one _).2 h5)
    have hbot : (RingHom.ker (idempotentComponentMk fb dd p ε)).map
        (algebraMap (LocalizedQuotientRing fb dd) (Localization.AtPrime (Q.comap (idempotentComponentMk fb dd p ε)))) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker]
      intro a ha
      have h7 : ε * a ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd)} :=
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_eq_zero_iff_mul_mem fb dd p ε hε2 a).1 (RingHom.mem_ker.1 ha)
      rw [hp0, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h7
      have hu : IsUnit (algebraMap (LocalizedQuotientRing fb dd) (Localization.AtPrime (Q.comap (idempotentComponentMk fb dd p ε))) ε) :=
        IsLocalization.map_units _ (⟨ε, hεQ⟩ : (Q.comap (idempotentComponentMk fb dd p ε)).primeCompl)
      have h8 := congrArg (algebraMap (LocalizedQuotientRing fb dd) (Localization.AtPrime (Q.comap (idempotentComponentMk fb dd p ε)))) h7
      rw [map_mul, map_zero] at h8
      exact RingHom.mem_ker.2 ((hu.mul_right_eq_zero).1 h8)
    have hspF : (Ideal.span (Set.range fb)).map (algebraMap (PresentationRing κ r N)
        (Localization.AtPrime ((Q.comap (idempotentComponentMk fb dd p ε)).comap (toAwayQuotient (Ideal.span (Set.range fb)) dd)))) =
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange (fun k' => algebraMap _
          (Localization.AtPrime ((Q.comap (idempotentComponentMk fb dd p ε)).comap (toAwayQuotient (Ideal.span (Set.range fb)) dd)))
          (fb k')) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    exact exists_localizationAtPrime_equiv_of_ideal_map_eq (Ideal.span (Set.range fb)) dd (idempotentComponentMk fb dd p ε)
      (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_surjective fb dd p ε) Q hbot θκ hθ _ hspF
  have hregD : ∀ (Q : Ideal (IdempotentComponentModP fb dd p ε)) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q) := by
    intro Q _
    obtain ⟨Ψ, -⟩ := hloc Q
    have := hregC _ (hfmem Q) (hddmem Q)
    exact IsRegularLocalRing.of_ringEquiv Ψ.symm
  have hdom : IsDomain (IdempotentComponentModP fb dd p ε) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.isDomainOfConnectedLocallyDomain _ hidem (fun Q _ => by
    have := hregD Q
    exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _)
  have hpart : ∀ (Q : Ideal (IdempotentComponentModP fb dd p ε)) [Q.IsPrime] (s' : ℕ) (ι : Fin s' → Fin r), Function.Injective ι →
      (∀ l, x (ι l) ∈ Q) → Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun l => algebraMap _ (Localization.AtPrime Q) (x (ι l))) := by
    intro Q _ s' ι hι hxQ
    rcases Nat.eq_zero_or_pos s' with hs0 | hs0
    · subst hs0
      exact ⟨fun l => l.elim0, linearIndependent_empty_type⟩
    obtain ⟨Ψ, hΨ⟩ := hloc Q
    obtain ⟨hl, hrs⟩ := hbd _ (hfmem Q) (hddmem Q) s' ι hι hs0 (fun l => by
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have := hxQ l
      rw [hxdef] at this
      dsimp only at this
      rw [hθ] at this
      exact this)
    have h1 := isPartRegularSystemOfParameters_map_ringEquiv Ψ.symm _ hrs
    have h2 : (fun l => Ψ.symm (Ideal.Quotient.mk _ (algebraMap _ _
        (MvPolynomial.X (Sum.inl (ι l)) : PresentationRing κ r N)))) =
        fun l => algebraMap _ (Localization.AtPrime Q) (x (ι l)) := by
      funext l
      rw [RingEquiv.symm_apply_eq, hxdef]
      exact (hΨ _).symm
    rw [h2] at h1
    exact isPartOfRegularSystemOfParameters_of_isPartRegularSystemOfParameters _ h1
  have hxne : ∀ i, x i ≠ 0 := by
    intro i hz
    obtain ⟨Q, hQm, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal (IdempotentComponentModP fb dd p ε)) bot_ne_top
    have _ := hQm.isPrime
    obtain ⟨hm, hli⟩ := hpart Q 1 (fun _ => i) (fun a b _ => Subsingleton.elim a b)
      (fun _ => by rw [hz]; exact Q.zero_mem)
    have h0 : (⟨_, hm 0⟩ : maximalIdeal (Localization.AtPrime Q)) = 0 :=
      Subtype.ext (by simp only [hz, map_zero, ZeroMemClass.coe_zero])
    exact hli.ne_zero 0 (by simp only []; rw [h0, map_zero])
  have hne : ∏ i, x i ^ α i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hxne i))
  have hsncD : ∀ (Q : Ideal (IdempotentComponentModP fb dd p ε)) [Q.IsPrime], IsSncAtPrime Q (∏ i, x i ^ α i) := by
    intro Q _
    refine ⟨hregD Q, ?_⟩
    set S' : Finset (Fin r) := Finset.univ.filter (fun i => x i ∈ Q ∧ 1 ≤ α i) with hSdef
    let ι : Fin S'.card → Fin r := fun l => (S'.equivFin.symm l : Fin r)
    have hι : Function.Injective ι := Subtype.val_injective.comp S'.equivFin.symm.injective
    have hιQ : ∀ l, x (ι l) ∈ Q ∧ 1 ≤ α (ι l) := fun l => (Finset.mem_filter.mp (S'.equivFin.symm l).2).2
    refine ⟨S'.card, fun l => algebraMap _ (Localization.AtPrime Q) (x (ι l)), fun l => α (ι l),
      hpart Q S'.card ι hι (fun l => (hιQ l).1), fun l => (hιQ l).2, ?_⟩
    rw [map_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => x i ∈ Q ∧ 1 ≤ α i), ← hSdef]
    have hu : IsUnit (∏ i ∈ Finset.univ.filter (fun i => ¬ (x i ∈ Q ∧ 1 ≤ α i)),
        algebraMap (IdempotentComponentModP fb dd p ε) (Localization.AtPrime Q) (x i ^ α i)) := by
      refine IsUnit.prod_iff.mpr (fun i hi => ?_)
      rw [map_pow]
      by_cases hyi : x i ∈ Q
      · have hα0 : α i = 0 := by
          by_contra h3
          exact (Finset.mem_filter.mp hi).2 ⟨hyi, Nat.one_le_iff_ne_zero.mpr h3⟩
        rw [hα0, pow_zero]; exact isUnit_one
      · exact (IsLocalization.map_units (Localization.AtPrime Q) (⟨x i, hyi⟩ : Q.primeCompl)).pow _
    have hprod : ∏ i ∈ S', algebraMap (IdempotentComponentModP fb dd p ε) (Localization.AtPrime Q) (x i ^ α i) =
        ∏ l, algebraMap (IdempotentComponentModP fb dd p ε) (Localization.AtPrime Q) (x (ι l)) ^ α (ι l) := by
      rw [← Finset.prod_coe_sort S', ← S'.equivFin.symm.prod_comp]
      simp only [map_pow, ι]
    rw [hprod, Ideal.span_singleton_mul_right_unit hu]
  letI alg : Algebra κ (IdempotentComponentModP fb dd p ε) := ((idempotentComponentMk fb dd p ε).comp (algebraMap κ (LocalizedQuotientRing fb dd))).toAlgebra
  have hC : ∀ a : κ, componentCoaction w fb dd hf hdd0 p ε hε2 (algebraMap κ (IdempotentComponentModP fb dd p ε) a) =
      single 0 (algebraMap κ (IdempotentComponentModP fb dd p ε) a) := fun a => by
    show componentCoaction w fb dd hf hdd0 p ε hε2 (idempotentComponentMk fb dd p ε (algebraMap κ (LocalizedQuotientRing fb dd) a)) =
      single 0 (idempotentComponentMk fb dd p ε (algebraMap κ (LocalizedQuotientRing fb dd) a))
    rw [componentCoaction_idempotentComponentMk, torusCoaction_algebraMap, mapRingHom_single]
  have hθmem : ∀ (e' : Fin n → ℤ) (y : PresentationRing κ r N), MvPolynomial.IsWeightedHomogeneous w y e' →
      θκ y ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded.coactionComponent (componentCoaction w fb dd hf hdd0 p ε hε2) hC e' := fun e' y hy => by
    rw [hθ]; exact (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded.mem_coactionComponent_iff hC _ _).2 (componentCoaction_of_isWeightedHomogeneous w fb dd hf hdd0 p ε hε2 hy)
  have hθC : ∀ a : κ, θκ (MvPolynomial.C a) = algebraMap κ (IdempotentComponentModP fb dd p ε) a := fun a => by rw [hθ]; rfl
  have hft : Algebra.FiniteType κ (IdempotentComponentModP fb dd p ε) := by
    haveI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.finiteType_localizedQuotientRing (Λ := κ) fb dd
    let φA : LocalizedQuotientRing fb dd →ₐ[κ] IdempotentComponentModP fb dd p ε := { idempotentComponentMk fb dd p ε with commutes' := fun _ => rfl }
    exact Algebra.FiniteType.of_surjective φA (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_surjective fb dd p ε)
  have hθxa : idempotentComponentMk fb dd p ε (toQuotientAway fb dd xa) = θκ xa := (hθ xa).symm
  let fwd : QuotientAway fb dd ⧸ Ideal.span {toQuotientAway fb dd xa} →+* IdempotentComponentModP fb dd p ε ⧸ Ideal.span {θκ xa} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (idempotentComponentMk fb dd p ε)) (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hθxa]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hfwd : ∀ a, fwd (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (idempotentComponentMk fb dd p ε a) := fun a =>
    Ideal.Quotient.lift_mk _ _ _
  let bwd0 : IdempotentComponentModP fb dd p ε →+* QuotientAway fb dd ⧸ Ideal.span {toQuotientAway fb dd xa} :=
    Ideal.Quotient.lift (Ideal.span {((p : ℕ) : LocalizedQuotientRing fb dd), 1 - ε}) (Ideal.Quotient.mk _)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (hker1 ha))
  have hbwd0 : ∀ a, bwd0 (idempotentComponentMk fb dd p ε a) = Ideal.Quotient.mk _ a := fun a => Ideal.Quotient.lift_mk _ _ _
  let bwd : IdempotentComponentModP fb dd p ε ⧸ Ideal.span {θκ xa} →+* QuotientAway fb dd ⧸ Ideal.span {toQuotientAway fb dd xa} :=
    Ideal.Quotient.lift _ bwd0 (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, ← hθxa, hbwd0, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), mul_zero])
  have hbwd : ∀ a, bwd (Ideal.Quotient.mk _ (idempotentComponentMk fb dd p ε a)) = Ideal.Quotient.mk _ a := fun a => by
    show bwd0 (idempotentComponentMk fb dd p ε a) = _
    exact hbwd0 a
  have e1 : fwd.comp bwd = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun z => ?_
    obtain ⟨a, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdempotentsUnderCoaction.idempotentComponentMk_surjective fb dd p ε z
    rw [RingHom.comp_apply, RingHom.comp_apply, hbwd, hfwd]; rfl
  have e2 : bwd.comp fwd = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, hfwd, hbwd]; rfl
  obtain ⟨F1, hF1⟩ : ∃ F1 : QuotientAway fb dd ⧸ Ideal.span {toQuotientAway fb dd xa} ≃+* IdempotentComponentModP fb dd p ε ⧸ Ideal.span {θκ xa},
      ∀ y, F1 (Ideal.Quotient.mk _ (toQuotientAway fb dd y)) = Ideal.Quotient.mk _ (θκ y) :=
    let Φ := RingEquiv.ofRingHom fwd bwd e1 e2
    have hΦ : ∀ z, Φ z = fwd z := fun _ => rfl
    ⟨Φ, fun y => by rw [hΦ, hfwd]; exact congrArg (Ideal.Quotient.mk _) (hθ y).symm⟩
  refine ⟨IdempotentComponentModP fb dd p ε, inferInstance, hdom, alg, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded.coactionComponent (componentCoaction w fb dd hf hdd0 p ε hε2) hC,
    gradedAlgebraCoaction hC (quotientCoaction_counit (span_natCast_one_sub_le_ker_torusCoaction w fb dd hf hdd0 p ε hε2) (torusCoaction_counit w fb dd hf hdd0))
      (quotientCoaction_coassoc (span_natCast_one_sub_le_ker_torusCoaction w fb dd hf hdd0 p ε hε2) (torusCoaction_coassoc w fb dd hf hdd0)),
    θκ, F1, hft, hθmem, hθC, ?_, ?_, ?_, hF1⟩
  · rw [← hxprod]; exact hne
  · exact hnuD
  · intro Q _; rw [← hxprod]; exact hsncD Q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
