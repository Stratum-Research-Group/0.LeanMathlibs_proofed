import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence MvPolynomial NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsPolydiscPointAgreeingOnSubalgebra (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e₀ m : ℕ} {s₀ : Fin e₀ → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s₀ t φ) : ExistsPolydiscPointAgreeingOnSubalgebra V Λ kb hB := by
  intro hAC K Kh Kb _ _ _ _ _ _ _ _ _ jj r F T ι X Th r₀ D zc x γ hD hzc hprod hr₀ hx hα hTh
  classical
  obtain ⟨I', J, μ, e, lam, phi, h₀, -, -, hlam, hXu, -, hind, ⟨B₀, hB₀, hh₀, hh₀0, hDR⟩,
    ⟨σ, Φz, hσX, hσt, hσl, hσp, hΦc⟩⟩ := hprod
  let I1 : Finset (Fin D.n) := I'.attach.image (fun i => σ.symm (Sum.inl i.1))
  let I2 : Finset (Fin D.n) := Finset.univ.image (fun l : {l : Fin zc.n // l ∉ J} => σ.symm (Sum.inr (Sum.inl l)))
  let I3 : Finset (Fin D.n) :=
    Finset.univ.image (fun i : {i : Fin r // i ∈ I'} => σ.symm (Sum.inr (Sum.inr (Sum.inl i))))
  refine ⟨I1 ∪ I2 ∪ I3, ?_, fun P Q j j' hP hQ hQR hpoly => ?_⟩
  · have c1 : I1.card ≤ I'.card := Finset.card_image_le.trans (by simp)
    have c2 : I2.card ≤ zc.n - J.card := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])
    have c3 : I3.card ≤ I'.card := Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe])
    have cJ : I'.card = J.card := by rw [← Fintype.card_coe I', ← Fintype.card_coe J]; exact Fintype.card_congr μ
    have cJn : J.card ≤ zc.n := by simpa using Finset.card_le_univ J
    have u1 := Finset.card_union_le (I1 ∪ I2) I3
    have u2 := Finset.card_union_le I1 I2
    omega
  have hdP : IsDistinguished V (j (D.C.definingEquation p)) := hP.2.2.1
  have hdQ : IsDistinguished V Q.ξ := Q.dist
  have : IsDomain (UntiltRing V Q.ξ) := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V _ hdQ).2.1
  have hB0le : ∀ z ∈ B₀, z ∈ D.R := fun z hz => by rw [hDR]; exact Algebra.subset_adjoin (Or.inl hz)
  have hιA : ∀ a : zc.A, ι (a : K) ∈ B₀ := fun a => by
    rw [hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))
  have hιD : ∀ a : zc.A, ι (a : K) ∈ D.R := fun a => hB0le _ (hιA a)
  have hσ := UntiltFieldNorm.exists_affineRing_preimage_coord (F := F) (ι := ι) (X := X) (D := D) (zc := zc) (I' := I') (J := J) lam phi hιD σ Φz
    hσX hσt hσl hσp hΦc
  let vR : ({i // i ∈ I'} ⊕ {i // i ∉ I'} ⊕ Fin e) → D.R :=
    Sum.elim (fun i => lam i.1) (Sum.elim (fun i => (hXu i.1 i.2).choose) (fun k => phi k))
  let lv : ({i // i ∈ I'} ⊕ {i // i ∉ I'} ⊕ Fin e) → Fin D.n :=
    Sum.elim (fun i => σ.symm (Sum.inr (Sum.inr (Sum.inl i))))
      (Sum.elim (fun i => σ.symm (Sum.inl i.1)) (fun k => σ.symm (Sum.inr (Sum.inr (Sum.inr k)))))
  have hvcoe : ∀ s, ((vR s : D.R) : Kh) = Sum.elim (fun i => ((lam i.1 : D.R) : Kh))
      (Sum.elim (fun i => X i.1) (fun k => ((phi k : D.R) : Kh))) s := by
    rintro (i | i | k)
    · rfl
    · exact (hXu i.1 i.2).choose_spec.1
    · rfl
  let ψ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.polynomialEvalHom ι zc.A D.R hιD vR
  have hinj : Function.Injective ψ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.polynomialEvalHom_injective ι zc.A D.R hιD vR (by
    intro P0 hP0; apply hind P0; convert hP0 using 2; funext s; exact (hvcoe s).symm)
  have hvl : ∀ s, D.ι (vR s) = Ideal.Quotient.mk _ (D.C.coord (lv s)) := by
    intro s
    obtain ⟨z, hz1, hz2⟩ := hσ (lv s)
    have hzs : z = vR s := by
      apply Subtype.ext; rw [hz2, hvcoe]
      rcases s with i | i | k <;> simp [lv]
    rw [← hzs, hz1]
  let v : ({i // i ∈ I'} ⊕ {i // i ∉ I'} ⊕ Fin e) → Kh := fun s => (vR s : Kh)
  let inv : ({i // i ∈ I'} ⊕ {i // i ∉ I'} ⊕ Fin e) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (fun _ => False))
  let ιA : zc.A →+* Kh := ι.toRingHom.comp zc.A.val.toRingHom
  have hψc : ∀ f, ((ψ f : D.R) : Kh) = eval₂ ιA v f := fun f => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.coe_polynomialEvalHom ι zc.A D.R hιD vR f
  have hev : ∀ f : MvPolynomial _ zc.A, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.IsLaurentPolynomial ιA v inv (eval₂ ιA v f) := fun f => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.isLaurentPolynomial_eval f
  have claim : ∀ b ∈ B₀, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.IsLaurentPolynomial ιA v inv b := by
    intro b hb
    rw [hB₀] at hb
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩
      · have := hev (C a); rw [eval₂_C] at this; exact this
      · have := hev (MvPolynomial.X (Sum.inl ⟨i, hi⟩)); rw [eval₂_X] at this; exact this
      · exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.isLaurentPolynomial_inv (s := (Sum.inl ⟨i, hi⟩ : {i // i ∈ I'} ⊕ {i // i ∉ I'} ⊕ Fin e)) trivial
          (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.coe_ne_zero_of_isUnit (hlam i hi).1)
      · have := hev (MvPolynomial.X (Sum.inr (Sum.inl ⟨i, hi⟩))); rw [eval₂_X] at this
        convert this using 1; exact ((hXu i hi).choose_spec.1).symm
      · have h1 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.isLaurentPolynomial_inv (ιA := ιA) (v := v) (inv := inv)
          (s := (Sum.inr (Sum.inl ⟨i, hi⟩) : {i // i ∈ I'} ⊕ {i // i ∉ I'} ⊕ Fin e)) trivial
          (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.coe_ne_zero_of_isUnit (hXu i hi).choose_spec.2)
        convert h1 using 2; exact ((hXu i hi).choose_spec.1).symm
      · have := hev (MvPolynomial.X (Sum.inr (Sum.inr k))); rw [eval₂_X] at this; exact this
    | algebraMap a =>
      have := hev (C (algebraMap Λ zc.A a)); rw [eval₂_C] at this
      convert this using 1
      simp [ιA, AlgHom.commutes]
    | add y z _ _ hy hz => exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.isLaurentPolynomial_add hy hz
    | mul y z _ _ hy hz => exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.isLaurentPolynomial_mul hy hz
  obtain ⟨N0, H, eH⟩ := claim h₀ hh₀
  let g : MvPolynomial _ zc.A := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.invertibleMonomialPolynomial inv * H
  have hh₀R : h₀ ∈ D.R := hB0le _ hh₀
  have hh₀iR : h₀⁻¹ ∈ D.R := by rw [hDR]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hh₀u : IsUnit (⟨h₀, hh₀R⟩ : D.R) :=
    isUnit_iff_exists_inv.2 ⟨⟨h₀⁻¹, hh₀iR⟩, Subtype.ext (by simp [hh₀0])⟩
  have hMu : IsUnit (ψ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.invertibleMonomialPolynomial inv)) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.invertibleMonomialPolynomial
    rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun s _ => ?_)
    rcases s with i | i | k
    · rw [if_pos (show inv (Sum.inl i) from trivial), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.polynomialEvalHom_X]; exact (hlam i.1 i.2).1
    · rw [if_pos (show inv (Sum.inr (Sum.inl i)) from trivial), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.polynomialEvalHom_X]
      exact (hXu i.1 i.2).choose_spec.2
    · rw [if_neg (show ¬ inv (Sum.inr (Sum.inr k)) from fun h => h), map_one]; exact isUnit_one
  have hψH : ψ H = ψ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.invertibleMonomialPolynomial inv) ^ N0 * ⟨h₀, hh₀R⟩ := by
    apply Subtype.ext
    rw [hψc, ← eH, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hψc, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.eval_invertibleMonomialPolynomial]
  have hgu : IsUnit (ψ g) := by
    show IsUnit (ψ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.invertibleMonomialPolynomial inv * H))
    rw [map_mul, hψH]; exact hMu.mul ((hMu.pow N0).mul hh₀u)
  have hsurj : ∀ z : D.R, ∃ (F' : MvPolynomial _ zc.A) (k : ℕ), z * ψ g ^ k = ψ F' := by
    intro z
    have hzR : (z : Kh) ∈ Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹}) := by rw [← hDR]; exact z.2
    obtain ⟨m, hm⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.exists_pow_mul_mem_of_mem_adjoin_inv B₀ hh₀ hh₀0 hzR
    obtain ⟨N, F1, eF1⟩ := claim _ hm
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.invertibleMonomialPolynomial inv ^ (m + N0 * m) * H ^ N * F1, m + N, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hψc, hψc]
    simp only [g, eval₂_mul, eval₂_pow]
    rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.eval_invertibleMonomialPolynomial, ← eF1, ← eH]
    ring
  have hspQ : Ideal.span {j' (D.C.definingEquation p)} = Ideal.span {Q.ξ} := hQ.2.2.2.1
  let eQ : UntiltRing V (j' (D.C.definingEquation p)) ≃+* UntiltRing V Q.ξ := Ideal.quotEquivOfEq hspQ
  let ιcod : zc.A →+* D.R := ιA.codRestrict D.R hιD
  let ηQ0 : zc.A →+* UntiltRing V Q.ξ := eQ.toRingHom.comp ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.liftModUntilt V D j').comp (D.ι.comp ιcod))
  have hηQ0 : ∀ (a : zc.A) (s : D.S), Ideal.Quotient.mk _ s = D.ι (ιcod a) →
      ηQ0 a = Ideal.Quotient.mk _ (j' s) := by
    intro a s hs
    show eQ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.liftModUntilt V D j' (D.ι (ιcod a))) = _
    rw [← hs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.inducedQuotientMap_mk]; rfl
  let vals0 : ({i // i ∈ I'} ⊕ {i // i ∉ I'} ⊕ Fin e) → UntiltRing V Q.ξ := fun s => Ideal.Quotient.mk _ (j (D.C.coord (lv s)))
  let Φ0 : MvPolynomial _ zc.A →+* UntiltRing V Q.ξ := eval₂Hom ηQ0 vals0
  let Φ : MvPolynomial _ zc.A →+* UntiltField V Q.ξ := (algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ)).comp Φ0
  let ρQ := UntiltFieldNorm.residueMap V hdQ
  let ρP := UntiltFieldNorm.residueMap V hdP
  let η0P : D.R →+* UntiltRing V (j (D.C.definingEquation p)) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.liftModUntilt V D j).comp D.ι
  have hψC : ∀ a, ψ (C a) = ιcod a := fun a => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.polynomialEvalHom_C ι zc.A D.R hιD vR a
  have hψX : ∀ s, ψ (MvPolynomial.X s) = vR s := fun s => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.polynomialEvalHom_X ι zc.A D.R hιD vR s
  have hres : ρQ.comp Φ0 = (ρP.comp η0P).comp ψ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun s => ?_)
    · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι (ιcod a))
      show ρQ (Φ0 (C a)) = ρP (η0P (ψ (C a)))
      have e3 : Φ0 (C a) = ηQ0 a := eval₂Hom_C _ _ _
      rw [e3, hηQ0 a s hs, hψC]
      show UntiltFieldNorm.residueMap V hdQ (Ideal.Quotient.mk _ (j' s)) =
        UntiltFieldNorm.residueMap V hdP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.liftModUntilt V D j (D.ι (ιcod a)))
      rw [← hs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.inducedQuotientMap_mk, UntiltFieldNorm.residueMap_mk, UntiltFieldNorm.residueMap_mk, UntiltFieldNorm.mk_constantCoeff_eq_iff]
      exact UntiltFieldNorm.v_constantCoeff_sub_lt_one_of_isNear V hQ.2.2.1 hpoly.1 s
    · show ρQ (Φ0 (MvPolynomial.X s)) = ρP (η0P (ψ (MvPolynomial.X s)))
      have e3 : Φ0 (MvPolynomial.X s) = vals0 s := eval₂Hom_X' _ _ _
      rw [e3, hψX]
      show UntiltFieldNorm.residueMap V hdQ (Ideal.Quotient.mk _ (j (D.C.coord (lv s)))) =
        UntiltFieldNorm.residueMap V hdP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.liftModUntilt V D j (D.ι (vR s)))
      rw [hvl, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.inducedQuotientMap_mk, UntiltFieldNorm.residueMap_mk, UntiltFieldNorm.residueMap_mk]
  have hresf : ∀ f, ρQ (Φ0 f) = ρP (η0P (ψ f)) := fun f => congrArg (fun h : MvPolynomial _ zc.A →+* _ => h f) hres
  have hunitP : ∀ z : D.R, IsUnit z → ρP (η0P z) ≠ 0 := fun z hz h0 => by
    have h1 := hz.map (ρP.comp η0P)
    rw [RingHom.comp_apply, h0] at h1; exact not_isUnit_zero h1
  have hΦ0g : Φ0 g ≠ 0 := by
    intro h0
    have := hresf g
    rw [h0, map_zero] at this
    exact hunitP _ hgu this.symm
  have hΦg : Φ g ≠ 0 := by
    show algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Φ0 g) ≠ 0
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hΦ0g
  obtain ⟨η'', hη''⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.exists_ringHom_comp_eq_of_localization ψ hinj g hgu hsurj Φ hΦg
  have hηψ : ∀ f, η'' (ψ f) = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Φ0 f) := fun f =>
    congrArg (fun h : MvPolynomial _ zc.A →+* UntiltField V Q.ξ => h f) hη''
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hΦle : ∀ f, untiltFieldNorm V Q.ξ (Φ f) ≤ 1 := by
    intro f
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Φ0 f)
    show untiltFieldNorm V Q.ξ (algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Φ0 f)) ≤ 1
    rw [← ha, UntiltFieldNorm.untiltFieldNorm_algebraMap_mk V hdQ]; exact (hN _ hdQ).2.2.2.2.2.1 a
  have hΦg1 : untiltFieldNorm V Q.ξ (Φ g) = 1 := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Φ0 g)
    show untiltFieldNorm V Q.ξ (algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Φ0 g)) = 1
    rw [← ha, UntiltFieldNorm.untiltFieldNorm_algebraMap_mk V hdQ]
    refine UntiltFieldNorm.untiltNorm_eq_one_of_residueMap_ne_zero V hdQ a ?_
    rw [ha]; intro h0; rw [hresf g] at h0; exact hunitP _ hgu h0
  have hle : ∀ z, untiltFieldNorm V Q.ξ (η'' z) ≤ 1 := by
    intro z
    obtain ⟨F', k, hk⟩ := hsurj z
    have e := congrArg η'' hk
    rw [map_mul, map_pow, hηψ, hηψ] at e
    have e' := congrArg (untiltFieldNorm V Q.ξ) e
    rw [UntiltFieldNorm.untiltFieldNorm_mul V hdQ, UntiltFieldNorm.untiltFieldNorm_pow V hdQ] at e'
    change untiltFieldNorm V Q.ξ (η'' z) * untiltFieldNorm V Q.ξ (Φ g) ^ k = untiltFieldNorm V Q.ξ (Φ F') at e'
    rw [hΦg1, one_pow, mul_one] at e'
    rw [e']; exact hΦle F'
  have hvC : ∀ (a : zc.A) (s : D.S), Ideal.Quotient.mk _ s = D.ι (ιcod a) →
      η'' (ιcod a) = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' s)) := by
    intro a s hs
    rw [← hψC, hηψ]
    have e3 : Φ0 (C a) = ηQ0 a := eval₂Hom_C _ _ _
    rw [e3, hηQ0 a s hs]
  have hQη := hQ.2.2.2.2
  have hΛQ : ∀ a : Λ, η'' (algebraMap Λ D.R a) = Q.η (algebraMap Λ Q.R a) := by
    intro a
    have e0 : ιcod (algebraMap Λ zc.A a) = algebraMap Λ D.R a := Subtype.ext (by simp [ιcod, ιA, AlgHom.commutes])
    obtain ⟨s0, hs0⟩ := Ideal.Quotient.mk_surjective (D.ι (ιcod (algebraMap Λ zc.A a)))
    rw [← e0, hvC _ s0 hs0, ← hQη (ιcod (algebraMap Λ zc.A a)) s0 hs0]
    congr 1
    apply Subtype.ext
    rw [e0]; simp
  obtain ⟨P'', hξ'', hR'', hmem'', hval''⟩ := UntiltFieldNorm.exists_untiltPoint_of_ringHom V hdQ D.R η''
    (fun i => by rw [hΛQ]; exact Q.adm i) (fun c => hle _)
  obtain ⟨ξ'', d'', R'', ηP'', k'', a'', b''⟩ := P''
  simp only at hξ'' hR'' hmem'' hval''
  subst hξ''
  have hval : ∀ z : D.R, ηP'' ⟨z, hmem'' z⟩ = η'' z := fun z => eq_of_heq (hval'' z)
  obtain ⟨ϖ₀, hϖ₀, hle₀⟩ := UntiltFieldNorm.exists_untiltNorm_sub_le_of_isNear V hQ.2.2.1 hpoly.1
  set IQ : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p ϖ₀, Q.ξ} with hIQ
  have hmemQ : ∀ s, j' s - j s ∈ IQ := fun s => by
    have h := hle₀ s
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span V hspQ] at h
    exact ((hN _ hdQ).2.2.2.1 _ ϖ₀).1 h
  have hξIQ : Q.ξ ∈ IQ := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hFFIQ : j (D.C.definingEquation p) ∈ IQ := by
    have h1 : j' (D.C.definingEquation p) ∈ IQ := by
      have h0 : j' (D.C.definingEquation p) ∈ Ideal.span {Q.ξ} := hspQ ▸ Ideal.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h0
      rw [← hc]; exact Ideal.mul_mem_left _ _ hξIQ
    have e2 : j (D.C.definingEquation p) = j' (D.C.definingEquation p) - (j' (D.C.definingEquation p) - j (D.C.definingEquation p)) := by ring
    rw [e2]; exact Ideal.sub_mem _ h1 (hmemQ _)
  let θ0 : D.S →+* WittVector p O ⧸ IQ := (Ideal.Quotient.mk IQ).comp j
  let θS : D.S ⧸ Ideal.span {D.C.definingEquation p} →+* WittVector p O ⧸ IQ := Ideal.Quotient.lift _ θ0 (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    show Ideal.Quotient.mk IQ (j (c * D.C.definingEquation p)) = 0
    rw [map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hFFIQ, mul_zero])
  let θP : D.R →+* WittVector p O ⧸ IQ := θS.comp D.ι
  let σQ : UntiltRing V Q.ξ →+* WittVector p O ⧸ IQ := Ideal.Quotient.lift _ (Ideal.Quotient.mk IQ) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ hξIQ))
  have hθP : ∀ (z : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι z → θP z = Ideal.Quotient.mk IQ (j s) := by
    intro z s hs; show θS (D.ι z) = _; rw [← hs]; rfl
  have hθ : σQ.comp Φ0 = θP.comp ψ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun s => ?_)
    · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι (ιcod a))
      show σQ (Φ0 (C a)) = θP (ψ (C a))
      have e3 : Φ0 (C a) = ηQ0 a := eval₂Hom_C _ _ _
      rw [e3, hηQ0 a s hs, hψC, hθP _ s hs]
      show Ideal.Quotient.mk IQ (j' s) = _
      exact Ideal.Quotient.eq.2 (hmemQ s)
    · show σQ (Φ0 (MvPolynomial.X s)) = θP (ψ (MvPolynomial.X s))
      have e3 : Φ0 (MvPolynomial.X s) = vals0 s := eval₂Hom_X' _ _ _
      rw [e3, hψX, hθP _ _ (hvl s).symm]
      rfl
  have hθf : ∀ f, σQ (Φ0 f) = θP (ψ f) := fun f => congrArg (fun h : MvPolynomial _ zc.A →+* _ => h f) hθ
  have hres' : ∀ (z : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι z →
      ∃ a : WittVector p O, η'' z = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ a) ∧
        untiltNorm V Q.ξ (a - j s) ≤ V.v ϖ₀ := by
    intro z s hs
    obtain ⟨a, ha⟩ := (UntiltFieldNorm.untiltFieldNorm_le_one_iff V hdQ _).1 (hle z)
    refine ⟨a, ha.symm, ?_⟩
    obtain ⟨F', k, hk⟩ := hsurj z
    have e := congrArg η'' hk
    rw [map_mul, map_pow, hηψ, hηψ, ← ha, ← map_pow, ← map_mul] at e
    have e1 := IsFractionRing.injective (UntiltRing V Q.ξ) (UntiltField V Q.ξ) e
    have e2 : σQ (Ideal.Quotient.mk _ a) * θP (ψ g) ^ k = θP z * θP (ψ g) ^ k := by
      have h2 := congrArg σQ e1
      rw [map_mul σQ, map_pow σQ, hθf F', hθf g, ← hk] at h2
      rw [h2, map_mul θP, map_pow θP]
    have e3 := ((hgu.map θP).pow k).mul_left_inj.1 e2
    rw [hθP z s hs] at e3
    have e4 : Ideal.Quotient.mk IQ a = Ideal.Quotient.mk IQ (j s) := e3
    exact ((hN _ hdQ).2.2.2.1 _ ϖ₀).2 (Ideal.Quotient.eq.1 e4)
  have hresc : ∀ (z : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι z →
      ∃ a : WittVector p O, η'' z = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ a) ∧
        V.v (WittVector.constantCoeff (a - j s)) < 1 := by
    intro z s hs
    obtain ⟨a, ha, hav⟩ := hres' z s hs
    exact ⟨a, ha, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm.untiltNorm_lt_one_iff hdQ _).1 (lt_of_le_of_lt hav hϖ₀)⟩
  have hpi1 : untiltFieldNorm V Q.ξ (η'' D.πR) < 1 := by
    obtain ⟨a, ha, hav⟩ := hresc D.πR (∏ i, D.C.coord i ^ D.C.α i) D.hπ.symm
    have v3 : V.v (WittVector.constantCoeff (j (∏ i, D.C.coord i ^ D.C.α i))) < 1 := by
      have h := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D P j hP).2.2
      rw [NNReal.coe_lt_one] at h
      exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm.untiltNorm_lt_one_iff hdP _).1 h
    have va : V.v (WittVector.constantCoeff a) < 1 := by
      have e : WittVector.constantCoeff a = WittVector.constantCoeff (a - j (∏ i, D.C.coord i ^ D.C.α i)) +
          WittVector.constantCoeff (j (∏ i, D.C.coord i ^ D.C.α i)) := by rw [map_sub]; ring
      rw [e]; exact lt_of_le_of_lt (V.v.map_add _ _) (max_lt hav v3)
    rw [ha, UntiltFieldNorm.untiltFieldNorm_algebraMap_mk V hdQ]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm.untiltNorm_lt_one_iff hdQ a).2 va
  have htrick : ∀ z₁ z₂ : D.R, D.ι z₁ = D.ι z₂ → η'' z₁ = η'' z₂ := fun z₁ z₂ h =>
    UntiltFieldNorm.eq_of_toChartQuotient_eq V hdQ D η'' hle hpi1 h
  obtain ⟨wP, hPw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t Kh p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  have hρ := UntiltFieldNorm.seminorm_unit_mul_monomial_eq_untiltNorm V hP hx hTh
  have hρpos : 0 < P.seminorm Th := UntiltFieldNorm.seminorm_pos_of_unit_mul_monomial V hP hPw (by omega) hx hα hTh
  have hρle : P.seminorm Th ≤ 1 := by rw [hρ]; exact_mod_cast (hN _ hdP).2.2.2.2.2.1 _
  have hpolyQ : ∀ i, (untiltNorm V Q.ξ (j' (D.C.coord i) - j (D.C.coord i)) : ℝ) <
      (if i ∈ I1 ∪ I2 ∪ I3 then P.seminorm Th else 1) * untiltNorm V Q.ξ (j (D.C.logFactor i)) := by
    intro i
    have h := hpoly.2 i
    simp only at h
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span V hspQ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span V hspQ, ← hρ] at h
    exact h
  obtain ⟨τ₀, hL⟩ := hP.2.1
  have hν : ∀ l, (0 : ℝ) < untiltNorm V Q.ξ (j (D.C.logFactor l)) := fun l => by
    exact_mod_cast UntiltFieldNorm.untiltNorm_logFactor_pos V hdQ D.C j τ₀ hL l
  have hνle : ∀ l, untiltNorm V Q.ξ (j (D.C.logFactor l)) ≤ 1 := fun l => (hN _ hdQ).2.2.2.2.2.1 _
  have htν : ∀ l, untiltNorm V Q.ξ (j (D.C.coord l)) ≤ untiltNorm V Q.ξ (j (D.C.logFactor l)) := by
    intro l
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
    split_ifs
    · exact le_rfl
    · rw [map_one, (hN _ hdQ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one]; exact (hN _ hdQ).2.2.2.2.2.1 _
  have hunitQ : ∀ (z : D.R) (l : Fin D.n), IsUnit z → D.ι z = Ideal.Quotient.mk _ (D.C.coord l) →
      untiltNorm V Q.ξ (j (D.C.coord l)) = 1 ∧ untiltNorm V Q.ξ (j' (D.C.coord l)) = 1 := by
    intro z l hz hzl
    have h1 : ρP (η0P z) = Ideal.Quotient.mk _ (WittVector.constantCoeff (j (D.C.coord l))) := by
      show UntiltFieldNorm.residueMap V hdP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.liftModUntilt V D j (D.ι z)) = _
      rw [hzl, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.inducedQuotientMap_mk, UntiltFieldNorm.residueMap_mk]
    have h2 := hunitP z hz
    rw [h1] at h2
    refine ⟨UntiltFieldNorm.untiltNorm_eq_one_of_residueMap_ne_zero V hdQ _ (by rwa [UntiltFieldNorm.residueMap_mk]), ?_⟩
    refine UntiltFieldNorm.untiltNorm_eq_one_of_residueMap_ne_zero V hdQ _ ?_
    rw [UntiltFieldNorm.residueMap_mk, (UntiltFieldNorm.mk_constantCoeff_eq_iff V _ _).2 (UntiltFieldNorm.v_constantCoeff_sub_lt_one_of_isNear V hQ.2.2.1 hpoly.1 (D.C.coord l))]; exact h2
  have hvX : ∀ s, η'' (vR s) = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j (D.C.coord (lv s)))) := by
    intro s
    rw [← hψX, hηψ]
    have e3 : Φ0 (MvPolynomial.X s) = vals0 s := eval₂Hom_X' _ _ _
    rw [e3]
  have hdist : ∀ (l : Fin D.n) (z : D.R), D.ι z = Ideal.Quotient.mk _ (D.C.coord l) →
      (untiltFieldNorm V Q.ξ (η'' z - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j (D.C.coord l)))) : ℝ) <
        P.seminorm Th * untiltNorm V Q.ξ (j (D.C.logFactor l)) := by
    intro l z hz
    obtain ⟨w, hw1, hw2⟩ := hσ l
    rw [htrick z w (hz.trans hw1.symm)]
    have fin0 : η'' w = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j (D.C.coord l))) →
        (untiltFieldNorm V Q.ξ (η'' w - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j (D.C.coord l)))) : ℝ) <
          P.seminorm Th * untiltNorm V Q.ξ (j (D.C.logFactor l)) := fun h => by
      rw [h, sub_self, (UntiltFieldNorm.untiltFieldNorm_eq_zero V hdQ 0).2 rfl, NNReal.coe_zero]; exact mul_pos hρpos (hν l)
    have finQ : l ∈ I1 ∪ I2 ∪ I3 → η'' w = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' (D.C.coord l))) →
        (untiltFieldNorm V Q.ξ (η'' w - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j (D.C.coord l)))) : ℝ) <
          P.seminorm Th * untiltNorm V Q.ξ (j (D.C.logFactor l)) := fun hl h => by
      rw [h, UntiltFieldNorm.untiltFieldNorm_sub_algebraMap_mk V hdQ]; have h2 := hpolyQ l; rwa [if_pos hl] at h2
    rcases hσl : σ l with i | l' | i | k
    · rw [hσl] at hw2
      simp only [Sum.elim_inl] at hw2
      by_cases hi : i ∈ I'
      · obtain ⟨hlu, hιx, -⟩ := hlam i hi
        set a : zc.A := zc.xA (μ ⟨i, hi⟩).1 with ha_def
        have hlam0 : ((lam i : D.R) : Kh) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent.coe_ne_zero_of_isUnit hlu
        have hιa : ι (a : K) = X i / ((lam i : D.R) : Kh) := hιx
        have hw : w = ιcod a * vR (Sum.inl ⟨i, hi⟩) := Subtype.ext (by
          rw [hw2, MulMemClass.coe_mul]
          show X i = ι (a : K) * ((lam i : D.R) : Kh)
          rw [hιa, div_mul_cancel₀ _ hlam0])
        have hlI1 : l ∈ I1 ∪ I2 ∪ I3 := Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, by rw [← hσl, Equiv.symm_apply_apply]⟩))
        have hl1I3 : lv (Sum.inl ⟨i, hi⟩) ∈ I1 ∪ I2 ∪ I3 :=
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
        obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (D.ι (ιcod a))
        have eη : η'' w = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' sa)) *
            algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j (D.C.coord (lv (Sum.inl ⟨i, hi⟩))))) := by
          rw [hw, map_mul, hvC a sa hsa, hvX]
        have eQ1 : algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' (D.C.coord l))) =
            algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' sa)) *
            algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' (D.C.coord (lv (Sum.inl ⟨i, hi⟩))))) := by
          rw [← hQη w (D.C.coord l) hw1.symm, ← hQη (ιcod a) sa hsa,
            ← hQη (vR (Sum.inl ⟨i, hi⟩)) _ (hvl _).symm, ← map_mul]
          congr 1
          apply Subtype.ext
          show (w : Kh) = ((ιcod a : D.R) : Kh) * ((vR (Sum.inl ⟨i, hi⟩) : D.R) : Kh)
          rw [hw, MulMemClass.coe_mul]
        set A1 := algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' (D.C.coord l)))
        set B1 := algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j (D.C.coord l)))
        set A2 := algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' (D.C.coord (lv (Sum.inl ⟨i, hi⟩)))))
        set B2 := algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j (D.C.coord (lv (Sum.inl ⟨i, hi⟩)))))
        set c := algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' sa))
        have hu2 := hunitQ (vR (Sum.inl ⟨i, hi⟩)) _ hlu (hvl _)
        have hA2 : untiltFieldNorm V Q.ξ A2 = 1 := by rw [UntiltFieldNorm.untiltFieldNorm_algebraMap_mk V hdQ]; exact hu2.2
        have hB2 : untiltFieldNorm V Q.ξ B2 = 1 := by rw [UntiltFieldNorm.untiltFieldNorm_algebraMap_mk V hdQ]; exact hu2.1
        have hid : A2 * (c * B2 - B1) = (A1 - B1) * B2 - B1 * (A2 - B2) := by rw [eQ1]; ring
        have hsub : ∀ y₁ y₂ : UntiltField V Q.ξ, untiltFieldNorm V Q.ξ (y₁ - y₂) ≤ max (untiltFieldNorm V Q.ξ y₁) (untiltFieldNorm V Q.ξ y₂) := by
          intro y₁ y₂
          rw [sub_eq_add_neg, ← UntiltFieldNorm.untiltFieldNorm_neg V hdQ y₂]; exact UntiltFieldNorm.untiltFieldNorm_add_le_max V hdQ _ _
        have hbd : untiltFieldNorm V Q.ξ (c * B2 - B1) ≤ max (untiltFieldNorm V Q.ξ (A1 - B1)) (untiltFieldNorm V Q.ξ B1 * untiltFieldNorm V Q.ξ (A2 - B2)) := by
          have e1 : untiltFieldNorm V Q.ξ (c * B2 - B1) = untiltFieldNorm V Q.ξ (A2 * (c * B2 - B1)) := by
            rw [UntiltFieldNorm.untiltFieldNorm_mul V hdQ, hA2, one_mul]
          rw [e1, hid]
          refine (hsub _ _).trans ?_
          rw [UntiltFieldNorm.untiltFieldNorm_mul V hdQ, UntiltFieldNorm.untiltFieldNorm_mul V hdQ, hB2, mul_one]
        have x1 : (untiltFieldNorm V Q.ξ (A1 - B1) : ℝ) < P.seminorm Th * untiltNorm V Q.ξ (j (D.C.logFactor l)) := by
          rw [UntiltFieldNorm.untiltFieldNorm_sub_algebraMap_mk V hdQ]; have h2 := hpolyQ l; rwa [if_pos hlI1] at h2
        have x3 : (untiltFieldNorm V Q.ξ (A2 - B2) : ℝ) < P.seminorm Th := by
          rw [UntiltFieldNorm.untiltFieldNorm_sub_algebraMap_mk V hdQ]; have h2 := hpolyQ (lv (Sum.inl ⟨i, hi⟩)); rw [if_pos hl1I3] at h2
          refine lt_of_lt_of_le h2 ?_
          exact mul_le_of_le_one_right hρpos.le (by exact_mod_cast hνle _)
        have x2 : (untiltFieldNorm V Q.ξ B1 : ℝ) ≤ untiltNorm V Q.ξ (j (D.C.logFactor l)) := by
          rw [UntiltFieldNorm.untiltFieldNorm_algebraMap_mk V hdQ]; exact_mod_cast htν l
        rw [eη]
        refine lt_of_le_of_lt (NNReal.coe_le_coe.2 hbd) ?_
        rw [NNReal.coe_max, NNReal.coe_mul]
        refine max_lt x1 ?_
        calc (untiltFieldNorm V Q.ξ B1 : ℝ) * untiltFieldNorm V Q.ξ (A2 - B2) ≤ untiltNorm V Q.ξ (j (D.C.logFactor l)) * untiltFieldNorm V Q.ξ (A2 - B2) :=
              mul_le_mul_of_nonneg_right x2 (NNReal.coe_nonneg _)
          _ < untiltNorm V Q.ξ (j (D.C.logFactor l)) * P.seminorm Th := mul_lt_mul_of_pos_left x3 (hν l)
          _ = P.seminorm Th * untiltNorm V Q.ξ (j (D.C.logFactor l)) := mul_comm _ _
      · apply fin0
        have hwv : w = vR (Sum.inr (Sum.inl ⟨i, hi⟩)) := Subtype.ext (by rw [hw2, hvcoe]; rfl)
        have hl : lv (Sum.inr (Sum.inl ⟨i, hi⟩)) = l := by
          show σ.symm (Sum.inl i) = l; rw [← hσl, Equiv.symm_apply_apply]
        rw [hwv, hvX, hl]
    · apply finQ
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l', Finset.mem_univ _, ?_⟩))
        rw [← hσl, Equiv.symm_apply_apply]
      · rw [hσl] at hw2
        have hwa : w = ιcod (zc.xA l'.1) := Subtype.ext (by rw [hw2]; rfl)
        rw [hwa]; exact hvC _ _ (by rw [← hwa, hw1])
    · apply fin0
      rw [hσl] at hw2
      have hwv : w = vR (Sum.inl i) := Subtype.ext (by rw [hw2]; rfl)
      have hl : lv (Sum.inl i) = l := by
        show σ.symm (Sum.inr (Sum.inr (Sum.inl i))) = l; rw [← hσl, Equiv.symm_apply_apply]
      rw [hwv, hvX, hl]
    · apply fin0
      rw [hσl] at hw2
      have hwv : w = vR (Sum.inr (Sum.inr k)) := Subtype.ext (by rw [hw2]; rfl)
      have hl : lv (Sum.inr (Sum.inr k)) = l := by
        show σ.symm (Sum.inr (Sum.inr (Sum.inr k))) = l; rw [← hσl, Equiv.symm_apply_apply]
      rw [hwv, hvX, hl]
  have hpi0 : 0 < untiltFieldNorm V Q.ξ (η'' D.πR) := by
    have e1 : η'' D.πR = η'' (∏ l, x l ^ D.C.α l) := htrick _ _ (by
      rw [D.hπ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial]; simp only [map_prod, map_pow, hx])
    rw [e1, map_prod]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [UntiltFieldNorm.untiltFieldNorm_eq_zero V hdQ, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, -, hl⟩ := h0
    rw [map_pow] at hl
    have hαl : D.C.α l ≠ 0 := fun h => by rw [h, pow_zero] at hl; exact one_ne_zero hl
    have hxs : l ∈ D.C.xs := by by_contra hn; exact hαl (D.C.α_zero l hn)
    have hxl : η'' (x l) = 0 := (pow_eq_zero_iff hαl).1 hl
    have hd := hdist l (x l) (hx l)
    rw [hxl, zero_sub, UntiltFieldNorm.untiltFieldNorm_neg V hdQ, UntiltFieldNorm.untiltFieldNorm_algebraMap_mk V hdQ] at hd
    have hνt : D.C.logFactor l = D.C.coord l := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor; rw [if_pos hxs]
    rw [hνt] at hd
    have : (untiltNorm V Q.ξ (j (D.C.coord l)) : ℝ) < untiltNorm V Q.ξ (j (D.C.coord l)) :=
      lt_of_lt_of_le hd (mul_le_of_le_one_left (NNReal.coe_nonneg _) hρle)
    exact lt_irrefl _ this
  have hv : ∀ z : D.R, UntiltPoint.seminorm (⟨Q.ξ, d'', R'', ηP'', k'', a'', b''⟩ : UntiltPoint V Λ Kh t) (z : Kh) =
      untiltFieldNorm V Q.ξ (η'' z) := by
    intro z
    unfold UntiltPoint.seminorm
    rw [dif_pos (hmem'' z)]
    exact congrArg (fun y => (untiltFieldNorm V Q.ξ y : ℝ)) (hval z)
  refine ⟨⟨Q.ξ, d'', R'', ηP'', k'', a'', b''⟩, rfl, ⟨RingHom.ker η'', RingHom.ker_isPrime _, hR''⟩, hmem'', ?_, ?_, ?_, ?_,
    ⟨ϖ₀, hϖ₀, ?_⟩, ?_⟩
  · intro a ha h1 h2
    refine heq_of_eq ?_
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι (ιcod ⟨a, ha⟩))
    have e1 : ηP'' ⟨ι a, h1⟩ = η'' (ιcod ⟨a, ha⟩) := hval (ιcod ⟨a, ha⟩)
    rw [e1, hvC _ s hs]
    exact (hQη (ιcod ⟨a, ha⟩) s hs).symm
  · intro z; rw [hv]; exact_mod_cast hle z
  · rw [hv]; exact_mod_cast hpi0
  · rw [hv]; exact_mod_cast hpi1
  · intro z s h hs
    have e1 : ηP'' ⟨z, h⟩ = η'' z := hval z
    rw [e1]; exact hres' z s hs
  · intro l z h hz
    have e1 : ηP'' ⟨z, h⟩ = η'' z := hval z
    show (untiltFieldNorm V Q.ξ (ηP'' ⟨z, h⟩ - _) : ℝ) < _
    rw [e1]; exact hdist l z hz

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
