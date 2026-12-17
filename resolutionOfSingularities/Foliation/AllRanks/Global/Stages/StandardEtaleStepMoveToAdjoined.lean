import Foliation.AllRanks.Global.Stages.StandardEtaleStepAdjoinedPresentation

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

section g0b

variable {A₂ : Type v} [CommRing A₂] {ρ n : ℕ} {δ₂ : Fin ρ → IntDerivation A₂} {cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂}
  {Cr : Type v} [CommRing Cr] (evC : MvPolynomial (Fin n) A₂ →+* Cr)
  {S : Type v} [CommRing S] [Algebra Cr S] [Algebra A₂ S]
  (P : StandardEtalePresentation Cr S) {T : Type u} [CommRing T] (κ : S →+* T)
  (hA : ∀ a, algebraMap A₂ S a = standardEtaleEvalBase (S := S) evC (C a))
  {h gt : Polynomial (MvPolynomial (Fin n) A₂)} (hh : h.map evC = P.f) (hg : gt.map evC = P.g)

theorem isUnit_standardEtaleAwayToAdjoined_g : IsUnit (standardEtaleAwayToAdjoined h gt (algebraMap _ (AwayDerivative h) gt)) := by
  rw [standardEtaleAwayToAdjoined_algebraMap]; exact (isUnit_derivative_and_g_away_standardEtaleDenominator (h := h) (gt := gt)).2

def standardEtaleLocalizedToAdjoined (h gt : Polynomial (MvPolynomial (Fin n) A₂)) :
    Localization.Away (algebraMap _ (AwayDerivative h) gt) →+* Localization.Away (standardEtaleDenominator h gt) :=
  IsLocalization.Away.lift (algebraMap _ (AwayDerivative h) gt) (g := standardEtaleAwayToAdjoined h gt) isUnit_standardEtaleAwayToAdjoined_g

theorem standardEtaleLocalizedToAdjoined_algebraMap (y : AwayDerivative h) :
    standardEtaleLocalizedToAdjoined h gt (algebraMap (AwayDerivative h) (Localization.Away (algebraMap _ (AwayDerivative h) gt)) y) = standardEtaleAwayToAdjoined h gt y :=
  IsLocalization.Away.lift_eq _ _ _

theorem standardEtaleLocalizedToAdjoined_comp_algebraMap :
    (standardEtaleLocalizedToAdjoined h gt).comp (algebraMap (AwayDerivative h) (Localization.Away (algebraMap _ (AwayDerivative h) gt))) = standardEtaleAwayToAdjoined h gt :=
  IsLocalization.Away.lift_comp _ _

include hA in

theorem localizedPresentationEval_comp_standardEtaleLocalizedToAdjoined :
    (localizedPresentationEval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) (isUnit_aeval_standardEtaleAdjoinedPoint_standardEtaleDenominator evC P hA hh hg)).comp (standardEtaleLocalizedToAdjoined h gt) =
      IsLocalization.Away.lift (algebraMap _ (AwayDerivative h) gt) (g := standardEtaleEvalAway evC P hh)
        (by rw [standardEtaleEvalAway_algebraMap]; exact isUnit_standardEtaleEvalPolynomial_of_map_eq_g evC P hg) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap _ (AwayDerivative h) gt))
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.derivative h))
  refine RingHom.ext (fun p => ?_)
  simp only [RingHom.comp_apply, standardEtaleLocalizedToAdjoined_algebraMap, standardEtaleAwayToAdjoined_algebraMap, localizedPresentationEval_algebraMap, IsLocalization.Away.lift_eq, standardEtaleEvalAway_algebraMap,
    aeval_standardEtaleAdjoinedPoint_adjoinLastVar evC P hA]

end g0b

section g0c

variable {A₂ : Type v} [CommRing A₂] {ρ n : ℕ} {δ₂ : Fin ρ → IntDerivation A₂} {cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂}
  {Cr : Type v} [CommRing Cr] (evC : MvPolynomial (Fin n) A₂ →+* Cr) (hsurj : Function.Surjective evC)
  {S : Type v} [CommRing S] [Algebra Cr S] [Algebra A₂ S]
  (P : StandardEtalePresentation Cr S)
  (hA : ∀ a, algebraMap A₂ S a = standardEtaleEvalBase (S := S) evC (C a))
  {h gt : Polynomial (MvPolynomial (Fin n) A₂)} (hh : h.map evC = P.f) (hg : gt.map evC = P.g)

def standardEtaleAdjoinedRelIdeal (evC : MvPolynomial (Fin n) A₂ →+* Cr) (h gt : Polynomial (MvPolynomial (Fin n) A₂)) :
    Ideal (Localization.Away (standardEtaleDenominator h gt)) :=
  ((((RingHom.ker evC).map (algebraMap _ (AwayDerivative h)) ⊔ Ideal.span {algebraMap _ (AwayDerivative h) h}).map
    (algebraMap (AwayDerivative h) (Localization.Away (algebraMap _ (AwayDerivative h) gt))))).map (standardEtaleLocalizedToAdjoined h gt)

theorem standardEtaleAwayToAdjoined_mem_standardEtaleAdjoinedRelIdeal (y : AwayDerivative h)
    (hy : y ∈ (RingHom.ker evC).map (algebraMap _ (AwayDerivative h)) ⊔ Ideal.span {algebraMap _ (AwayDerivative h) h}) :
    standardEtaleAwayToAdjoined h gt y ∈ standardEtaleAdjoinedRelIdeal evC h gt := by
  rw [← standardEtaleLocalizedToAdjoined_algebraMap]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hy)

include hA hh in
theorem standardEtaleAdjoinedRelIdeal_le_ker (hu0 : IsUnit (aeval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt))) :
    standardEtaleAdjoinedRelIdeal evC h gt ≤ RingHom.ker (localizedPresentationEval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) hu0) := by
  rw [standardEtaleAdjoinedRelIdeal, Ideal.map_map, standardEtaleLocalizedToAdjoined_comp_algebraMap, Ideal.map_le_iff_le_comap]
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    have hr' : evC r = 0 := hr
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, algebraMap_awayDerivative_eq h r, standardEtaleAwayToAdjoined_algebraMap, localizedPresentationEval_algebraMap,
      aeval_standardEtaleAdjoinedPoint_adjoinLastVar evC P hA]
    simp [hr']
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker,
      standardEtaleAwayToAdjoined_algebraMap, localizedPresentationEval_algebraMap, aeval_standardEtaleAdjoinedPoint_adjoinLastVar evC P hA, standardEtaleEvalPolynomial_eq_zero_of_map_eq_f evC P hh]

include hsurj hA hh hg in
theorem ker_eval_eq_standardEtaleAdjoinedRelIdeal_and_surjective (hu0 : IsUnit (aeval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt))) :
    RingHom.ker (localizedPresentationEval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) hu0) = standardEtaleAdjoinedRelIdeal evC h gt ∧
      Function.Surjective (localizedPresentationEval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) hu0) := by
  set I := standardEtaleAdjoinedRelIdeal evC h gt with hI
  set ψ := localizedPresentationEval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) hu0 with hψ
  let algG := algebraMap (MvPolynomial (Fin (n + 1)) A₂) (Localization.Away (standardEtaleDenominator h gt))
  let χ0 : MvPolynomial (Fin n) A₂ →+* (Localization.Away (standardEtaleDenominator h gt) ⧸ I) :=
    (Ideal.Quotient.mk I).comp (algG.comp (rename Fin.castSucc).toRingHom)
  have hsig : ∀ q, algG (adjoinLastVar A₂ n q) = standardEtaleAwayToAdjoined h gt (algebraMap _ (AwayDerivative h) q) := fun q => (standardEtaleAwayToAdjoined_algebraMap q).symm
  have hχ0 : ∀ r ∈ RingHom.ker evC, χ0 r = 0 := by
    intro r hr
    show Ideal.Quotient.mk I (algG (rename Fin.castSucc r)) = 0
    rw [← adjoinLastVar_C, hsig, Ideal.Quotient.eq_zero_iff_mem]
    apply standardEtaleAwayToAdjoined_mem_standardEtaleAdjoinedRelIdeal
    rw [← algebraMap_awayDerivative_eq h r]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr)
  let χC : Cr →+* (Localization.Away (standardEtaleDenominator h gt) ⧸ I) :=
    (Ideal.Quotient.lift (RingHom.ker evC) χ0 hχ0).comp
      (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom
  have hχC : ∀ m, χC (evC m) = χ0 m := by
    intro m
    have e : (RingHom.quotientKerEquivOfSurjective hsurj).symm (evC m) = Ideal.Quotient.mk _ m := by
      rw [RingEquiv.symm_apply_eq]; rfl
    show Ideal.Quotient.lift _ χ0 hχ0 ((RingHom.quotientKerEquivOfSurjective hsurj).symm (evC m)) = χ0 m
    rw [e, Ideal.Quotient.lift_mk]
  letI : Algebra Cr (Localization.Away (standardEtaleDenominator h gt) ⧸ I) := χC.toAlgebra
  have halg : algebraMap Cr (Localization.Away (standardEtaleDenominator h gt) ⧸ I) = χC := rfl
  set xb : Localization.Away (standardEtaleDenominator h gt) ⧸ I := Ideal.Quotient.mk I (algG (X (Fin.last n))) with hxb
  have hev : ∀ q, Polynomial.eval₂ χ0 xb q = Ideal.Quotient.mk I (algG (adjoinLastVar A₂ n q)) := by
    intro q
    have := Polynomial.hom_eval₂ q (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
      ((Ideal.Quotient.mk I).comp algG) (X (Fin.last n))
    exact this.symm
  have hχ0C : (algebraMap Cr (Localization.Away (standardEtaleDenominator h gt) ⧸ I)).comp evC = χ0 :=
    RingHom.ext fun m => by rw [RingHom.comp_apply, halg, hχC]
  have hmap : P.HasMap xb := by
    constructor
    · rw [← hh, Polynomial.aeval_def, Polynomial.eval₂_map, hχ0C, hev, hsig, Ideal.Quotient.eq_zero_iff_mem]
      exact standardEtaleAwayToAdjoined_mem_standardEtaleAdjoinedRelIdeal evC _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · rw [← hg, Polynomial.aeval_def, Polynomial.eval₂_map, hχ0C, hev]
      exact (isUnit_derivative_and_g_away_standardEtaleDenominator (h := h) (gt := gt)).2.map _
  let θ : S →ₐ[Cr] (Localization.Away (standardEtaleDenominator h gt) ⧸ I) := (P.lift xb hmap).comp P.equivRing.toAlgHom
  have hθ : (θ : S →+* _).comp ψ = Ideal.Quotient.mk I := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (standardEtaleDenominator h gt))
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hψ, localizedPresentationEval_algebraMap, aeval_C, hA]
      show θ (algebraMap Cr S (evC (C a))) = _
      rw [AlgHom.commutes, halg, hχC]
      show Ideal.Quotient.mk I (algG (rename Fin.castSucc (C a))) = _
      rw [rename_C]
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hψ, localizedPresentationEval_algebraMap, aeval_X]
      induction j using Fin.lastCases with
      | last =>
        rw [standardEtaleAdjoinedPoint, Fin.snoc_last]
        show P.lift xb hmap (P.equivRing P.x) = _
        rw [StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X]
      | cast j =>
        rw [standardEtaleAdjoinedPoint, Fin.snoc_castSucc]
        show θ (algebraMap Cr S (evC (X j))) = _
        rw [AlgHom.commutes, halg, hχC]
        show Ideal.Quotient.mk I (algG (rename Fin.castSucc (X j))) = _
        rw [rename_X]
  have hker : RingHom.ker ψ ≤ I := by
    intro y hy
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := RingHom.congr_fun hθ y
    rw [RingHom.comp_apply, RingHom.mem_ker.mp hy, map_zero] at this
    exact this.symm
  refine ⟨le_antisymm hker (standardEtaleAdjoinedRelIdeal_le_ker evC P hA hh hu0), ?_⟩

  let ψb : (Localization.Away (standardEtaleDenominator h gt) ⧸ I) →+* S :=
    Ideal.Quotient.lift I ψ (fun a ha => standardEtaleAdjoinedRelIdeal_le_ker evC P hA hh hu0 ha)
  have hψb : ∀ y, ψb (Ideal.Quotient.mk I y) = ψ y := fun y => Ideal.Quotient.lift_mk _ _ _
  let ψA : (Localization.Away (standardEtaleDenominator h gt) ⧸ I) →ₐ[Cr] S :=
    { ψb with
      commutes' := fun c => by
        obtain ⟨m, rfl⟩ := hsurj c
        show ψb (χC (evC m)) = _
        rw [hχC]
        show ψb (Ideal.Quotient.mk I (algG (rename Fin.castSucc m))) = _
        rw [hψb, hψ, localizedPresentationEval_algebraMap, aeval_rename]
        have hc : (standardEtaleAdjoinedPoint evC P) ∘ Fin.castSucc = fun j => standardEtaleEvalBase (S := S) evC (X j) :=
          _root_.funext fun j => by simp [standardEtaleAdjoinedPoint]
        rw [hc, aeval_standardEtaleEvalBase_X evC hA]
        rfl }
  have hcomp : ψA.comp (P.lift xb hmap) = P.equivRing.symm.toAlgHom := by
    apply StandardEtalePair.hom_ext
    rw [AlgHom.comp_apply, StandardEtalePair.lift_X]
    show ψb (Ideal.Quotient.mk I (algG (X (Fin.last n)))) = P.equivRing.symm P.X
    rw [hψb, hψ, localizedPresentationEval_algebraMap, aeval_X, standardEtaleAdjoinedPoint, Fin.snoc_last, StandardEtalePresentation.equivRing_symm_X]
  intro s
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (P.lift xb hmap (P.equivRing s))
  refine ⟨y, ?_⟩
  rw [← hψb, hy]
  have := congrArg (fun F => F (P.equivRing s)) hcomp
  simp only [AlgHom.comp_apply] at this
  show ψA _ = s
  rw [this]
  simp

end g0c

end Foliation.AllRanks.Global.Stages

end
