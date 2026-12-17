import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ValuationResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence MvPolynomial
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem untiltFieldNorm_algebraMap_mk (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (a : WittVector p O) :
    untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ a)) = untiltNorm V ξ a := by
  have hC := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hd
  rw [hC.2.2.2.2.2.1, hC.1]

theorem untiltFieldNorm_sub_algebraMap_mk (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (a b : WittVector p O) :
    untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ a) -
      algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ b)) = untiltNorm V ξ (a - b) := by
  rw [← map_sub, ← map_sub, untiltFieldNorm_algebraMap_mk V hd]

theorem untiltFieldNorm_one (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) : untiltFieldNorm V ξ 1 = 1 := by
  have e : (1 : UntiltField V ξ) = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ 1) := by
    rw [map_one, map_one]
  rw [e, untiltFieldNorm_algebraMap_mk V hd]
  exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem untiltFieldNorm_mul (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (z₁ z₂ : UntiltField V ξ) :
    untiltFieldNorm V ξ (z₁ * z₂) = untiltFieldNorm V ξ z₁ * untiltFieldNorm V ξ z₂ :=
  (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hd).2.2.1 z₁ z₂

theorem untiltFieldNorm_pow (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (z : UntiltField V ξ) (m : ℕ) :
    untiltFieldNorm V ξ (z ^ m) = untiltFieldNorm V ξ z ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, untiltFieldNorm_one V hd]
  | succ m ih => rw [pow_succ, untiltFieldNorm_mul V hd, ih, pow_succ]

theorem untiltFieldNorm_add_le_max (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (z₁ z₂ : UntiltField V ξ) :
    untiltFieldNorm V ξ (z₁ + z₂) ≤ max (untiltFieldNorm V ξ z₁) (untiltFieldNorm V ξ z₂) :=
  (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hd).2.2.2.1 z₁ z₂

theorem untiltFieldNorm_eq_zero (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (z : UntiltField V ξ) :
    untiltFieldNorm V ξ z = 0 ↔ z = 0 :=
  (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hd).2.2.2.2.1 z

theorem untiltFieldNorm_neg (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (z : UntiltField V ξ) :
    untiltFieldNorm V ξ (-z) = untiltFieldNorm V ξ z := by
  have e : (-1 : UntiltField V ξ) = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (-1)) := by
    rw [map_neg, map_one, map_neg, map_one]
  have h1 : untiltFieldNorm V ξ (-1) = 1 := by
    rw [e, untiltFieldNorm_algebraMap_mk V hd]
    exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd).2.2.2.2.2.2.2.2.2.1 (-1) isUnit_one.neg
  rw [← neg_one_mul, untiltFieldNorm_mul V hd, h1, one_mul]

theorem untiltFieldNorm_le_one_iff (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (z : UntiltField V ξ) :
    untiltFieldNorm V ξ z ≤ 1 ↔ ∃ a : WittVector p O, algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ a) = z := by
  rw [(Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hd).2.2.2.2.2.2 z]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩
end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

theorem eq_of_toChartQuotient_eq (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (η : D.R →+* UntiltField V ξ) (hle : ∀ z, untiltFieldNorm V ξ (η z) ≤ 1) (hpi : untiltFieldNorm V ξ (η D.πR) < 1) {z₁ z₂ : D.R}
    (h : D.ι z₁ = D.ι z₂) : η z₁ = η z₂ := by
  have hb : ∀ m : ℕ, untiltFieldNorm V ξ (η (z₁ - z₂)) ≤ untiltFieldNorm V ξ (η D.πR) ^ m := by
    intro m
    obtain ⟨w, hw⟩ := (D.modπ m).2 (z₁ - z₂) ⟨0, by rw [map_sub, h, sub_self, mul_zero, map_zero]⟩
    rw [hw, map_mul, map_pow, untiltFieldNorm_mul V hd, untiltFieldNorm_pow V hd]
    exact mul_le_of_le_one_right bot_le (hle w)
  have h0 : untiltFieldNorm V ξ (η (z₁ - z₂)) = 0 := by
    by_contra hne
    have hpos : 0 < untiltFieldNorm V ξ (η (z₁ - z₂)) := pos_iff_ne_zero.2 hne
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos hpi
    exact absurd (hb m) (not_le.2 hm)
  rw [untiltFieldNorm_eq_zero V hd, map_sub, sub_eq_zero] at h0
  exact h0

variable [FaithfulSMul Λ K]

theorem seminorm_unit_mul_monomial_eq_untiltNorm (V : PerfectCompleteValuation p O) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {P : UntiltPoint V Λ K t}
    {j : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j) {x : Fin D.n → D.R} {γ : Fin D.n → ℕ}
    (hx : ∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) {Th : K}
    (hTh : ∃ u : D.R, IsUnit u ∧ Th = (u : K) * ∏ l, ((x l : D.R) : K) ^ γ l) :
    P.seminorm Th = untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) := by
  obtain ⟨w, hPw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t K p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  obtain ⟨u, hu, rfl⟩ := hTh
  have hmem : ∀ y : D.R, (y : K) ∈ w.R := fun y => by rw [hPw.1]; exact hP.1 y
  have hs : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (∏ l, D.C.coord l ^ γ l) = D.ι (∏ l, x l ^ γ l) := by
    simp only [map_prod, map_pow, hx]
  have hv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j hP (∏ l, x l ^ γ l) _ hs
  have e : (∏ l, ((x l : D.R) : K) ^ γ l) = ((∏ l, x l ^ γ l : D.R) : K) := by push_cast; rfl
  obtain ⟨uu, rfl⟩ := hu
  have hinv : ((uu : D.R) : K) * (((uu⁻¹ : D.Rˣ) : D.R) : K) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  have hu1 : w.v ((uu : D.R) : K) * w.v (((uu⁻¹ : D.Rˣ) : D.R) : K) = 1 := by
    rw [← w.mul _ (hmem _) _ (hmem _), hinv, w.one]
  have hle1 : w.v ((uu : D.R) : K) ≤ 1 := by
    rw [hPw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j hP _
  have hle2 : w.v (((uu⁻¹ : D.Rˣ) : D.R) : K) ≤ 1 := by
    rw [hPw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j hP _
  have hw1 : w.v ((uu : D.R) : K) = 1 := by
    refine le_antisymm hle1 ?_
    calc (1 : ℝ) = _ := hu1.symm
      _ ≤ w.v ((uu : D.R) : K) * 1 := mul_le_mul_of_nonneg_left hle2 (w.nonneg _)
      _ = _ := mul_one _
  rw [← hPw.2, e, w.mul _ (hmem _) _ (hmem _), hw1, one_mul, hPw.2, hv]
end

section
variable {Λ K Kh κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field κ]
  [Field Kb] [Algebra κ Kb] {jj r : ℕ}

theorem exists_affineRing_preimage_coord {F : EquivariantBoundaryVariety Λ K jj} {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh}
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh κ Kb} {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}
    {I' : Finset (Fin r)} {J : Finset (Fin zc.n)} {e : ℕ} (lam : Fin r → D.R) (phi : Fin e → D.R)
    (hιD : ∀ a : zc.A, ι (a : K) ∈ D.R)
    (σ : Fin D.n ≃ Fin r ⊕ {l : Fin zc.n // l ∉ J} ⊕ {i : Fin r // i ∈ I'} ⊕ Fin e) (Φ : zc.S →+* D.S)
    (hσX : ∀ l i, σ l = Sum.inl i → ((D.XR l : D.R) : Kh) = X i ∧ l ∈ D.C.xs)
    (hσt : ∀ l (l' : {l : Fin zc.n // l ∉ J}), σ l = Sum.inr (Sum.inl l') → Φ (zc.C.coord l'.1) = D.C.coord l)
    (hσl : ∀ l (i : {i : Fin r // i ∈ I'}), σ l = Sum.inr (Sum.inr (Sum.inl i)) →
      D.ι (lam i.1) = Ideal.Quotient.mk _ (D.C.coord l))
    (hσp : ∀ l k, σ l = Sum.inr (Sum.inr (Sum.inr k)) → D.ι (phi k) = Ideal.Quotient.mk _ (D.C.coord l))
    (hΦc : ∀ (a : zc.A) (x : D.R) (s₀ : zc.S), (x : Kh) = ι (a : K) → zc.fch.ι a = Ideal.Quotient.mk _ s₀ →
      D.ι x = Ideal.Quotient.mk _ (Φ s₀)) :
    ∀ l, ∃ w : D.R, D.ι w = Ideal.Quotient.mk _ (D.C.coord l) ∧
      (w : Kh) = Sum.elim X (Sum.elim (fun l' : {l : Fin zc.n // l ∉ J} => ι ((zc.xA l'.1 : zc.A) : K))
        (Sum.elim (fun i : {i : Fin r // i ∈ I'} => ((lam i.1 : D.R) : Kh))
          (fun k => ((phi k : D.R) : Kh)))) (σ l) := by
  intro l
  rcases h : σ l with i | l' | i | k
  · obtain ⟨h1, h2⟩ := hσX l i h
    exact ⟨D.XR l, D.hX l h2, h1⟩
  · refine ⟨⟨ι ((zc.xA l'.1 : zc.A) : K), hιD _⟩, ?_, rfl⟩
    rw [hΦc (zc.xA l'.1) _ (zc.C.coord l'.1) rfl (zc.hx l'.1), hσt l l' h]
  · exact ⟨lam i.1, hσl l i h, rfl⟩
  · exact ⟨phi k, hσp l k h, rfl⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
