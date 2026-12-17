import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.AdjoinEvalUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GaussContentFractions

variable {Λ K Kh : Type*} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]

theorem exists_eq_div_not_mem_of_eval₂_eq_mul (ι : K →ₐ[Λ] Kh) (A : Subalgebra Λ K) {ν : Type} (v : ν → Kh) (R : Subalgebra Λ Kh)
    (hind : ∀ P : MvPolynomial ν K, MvPolynomial.eval₂ ι.toRingHom v P = 0 → P = 0)
    (hιA : ∀ a ∈ A, ι a ∈ R) (hv : ∀ i, v i ∈ R) (𝔮 : Ideal R) (P P' : MvPolynomial ν A) (y : Kh)
    (hP : MvPolynomial.eval₂ (ι.toRingHom.comp A.val.toRingHom) v P = y)
    (x : K) (hP' : MvPolynomial.eval₂ (ι.toRingHom.comp A.val.toRingHom) v P' = ι x * y)
    (hyR : y ∈ R) (hyq : (⟨y, hyR⟩ : R) ∉ 𝔮) (a₀ b₀ : K) (hb₀ : b₀ ≠ 0) (hx : x = a₀ / b₀) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ hb : ι b ∈ R, (⟨ι b, hb⟩ : R) ∉ 𝔮 ∧ x = a / b := by
  let g : A →+* Kh := ι.toRingHom.comp A.val.toRingHom
  let fR : A →+* R := RingHom.codRestrict g R (fun a => hιA a a.2)
  let vR : ν → R := fun i => ⟨v i, hv i⟩
  have hev : ((MvPolynomial.eval₂ fR vR P : R) : Kh) = y := by
    rw [← hP]
    show R.val.toRingHom _ = _
    rw [MvPolynomial.hom_eval₂]
    rfl
  obtain ⟨d, hd⟩ : ∃ d, fR (P.coeff d) ∉ 𝔮 := by
    by_contra hcon
    push Not at hcon
    apply hyq
    have e : (⟨y, hyR⟩ : R) = MvPolynomial.eval₂ fR vR P := Subtype.ext hev.symm
    rw [e, MvPolynomial.eval₂_eq]
    exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_right _ _ (hcon c)
  have hxb : ι x * ι b₀ = ι a₀ := by
    rw [← map_mul, hx, div_mul_cancel₀ _ hb₀]
  have hpoly : MvPolynomial.C b₀ * MvPolynomial.map A.val.toRingHom P' =
      MvPolynomial.C a₀ * MvPolynomial.map A.val.toRingHom P := by
    rw [← sub_eq_zero]
    apply hind
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map]
    rw [hP, hP']
    show ι b₀ * (ι x * y) - ι a₀ * y = 0
    rw [← hxb]
    ring
  have hcoef : b₀ * (P'.coeff d).1 = a₀ * (P.coeff d).1 := by
    have := congrArg (MvPolynomial.coeff d) hpoly
    simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using this
  have hfR : ∀ a : A, ((fR a : R) : Kh) = ι a := fun _ => rfl
  have hb : (P.coeff d).1 ≠ 0 := by
    intro h0
    apply hd
    have : fR (P.coeff d) = 0 := Subtype.ext (by rw [hfR, h0, map_zero]; rfl)
    rw [this]; exact 𝔮.zero_mem
  refine ⟨(P'.coeff d).1, (P'.coeff d).2, (P.coeff d).1, (P.coeff d).2, hιA _ (P.coeff d).2, hd, ?_⟩
  rw [hx, div_eq_div_iff hb₀ hb]
  linear_combination (-1 : K) * hcoef

universe u

open Set in
theorem existsFractionOfGaussContent : ExistsFractionOfGaussContent.{u} := by
  intro Λ K Kh _ _ _ _ _ ι A ν v U h₀ R hind hh₀ hh₀0 hRle hSR hfrac 𝔮 h𝔮 x w hw hxw
  let B : Subalgebra Λ Kh := Algebra.adjoin Λ ((ι '' (A : Set K)) ∪ Set.range v)
  let D : Submonoid Kh := unitsInterSubmonoid B R
  have hιA : ∀ a ∈ A, ι a ∈ R := fun a ha => hSR (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  have hvR : ∀ i, v i ∈ R := fun i => hSR (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hvinv : ∀ i ∈ U, (v i)⁻¹ ∈ R := fun i hi => hSR (Or.inl (Or.inr ⟨i, hi, rfl⟩))
  have hh₀inv : h₀⁻¹ ∈ R := hSR (Or.inr rfl)
  have hv0 : ∀ i, v i ≠ 0 := by
    intro i h
    exact MvPolynomial.X_ne_zero i (hind (MvPolynomial.X i) (by simp [h]))
  have hBR : B ≤ R := Algebra.adjoin_le (by
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact hιA a ha
    · exact hvR i)
  have hDB : ∀ d ∈ D, d ∈ B := fun d hd => hd.1
  have hvD : ∀ i ∈ U, v i ∈ D := fun i hi =>
    ⟨Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), hvR i, isUnit_of_inv_mem R _ (hvinv i hi) (hv0 i)⟩
  have gen0 : ∀ s ∈ (ι '' (A : Set K)) ∪ Set.range v ∪ (fun i => (v i)⁻¹) '' U, ∃ d ∈ D, s * d ∈ B := by
    rintro _ ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact ⟨1, D.one_mem, by rw [mul_one]; exact Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)⟩
    · exact ⟨1, D.one_mem, by rw [mul_one]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
    · exact ⟨v i, hvD i hi, by rw [inv_mul_cancel₀ (hv0 i)]; exact B.one_mem⟩
  have hSle : Algebra.adjoin Λ ((ι '' (A : Set K)) ∪ Set.range v ∪ (fun i => (v i)⁻¹) '' U ∪ {h₀⁻¹}) ≤ R :=
    Algebra.adjoin_le hSR
  have h₀R : h₀ ∈ R := hSle (Algebra.adjoin_mono Set.subset_union_left hh₀)
  obtain ⟨e₀, he₀, hh₀e⟩ := exists_mul_mem_of_mem_adjoin B D hDB gen0 hh₀
  have h₀eD : h₀ * e₀ ∈ D := by
    refine ⟨hh₀e, R.mul_mem h₀R he₀.2.1, ?_⟩
    have e : (⟨h₀ * e₀, R.mul_mem h₀R he₀.2.1⟩ : R) = ⟨h₀, h₀R⟩ * ⟨e₀, he₀.2.1⟩ := rfl
    rw [e]
    exact (isUnit_of_inv_mem R h₀R hh₀inv hh₀0).mul he₀.2.2
  have gen1 : ∀ s ∈ (ι '' (A : Set K)) ∪ Set.range v ∪ (fun i => (v i)⁻¹) '' U ∪ {h₀⁻¹},
      ∃ d ∈ D, s * d ∈ B := by
    rintro s (hs | hs)
    · exact gen0 s hs
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨h₀ * e₀, h₀eD, by rw [← mul_assoc, inv_mul_cancel₀ hh₀0, one_mul]; exact he₀.1⟩
  have clearR : ∀ r ∈ R, ∃ d ∈ D, r * d ∈ B := fun r hr => exists_mul_mem_of_mem_adjoin B D hDB gen1 (hRle hr)
  obtain ⟨d₁, hd₁, h1⟩ := clearR w w.2
  obtain ⟨d₂, hd₂, h2⟩ := clearR _ hxw
  have hy : (w : Kh) * d₁ * d₂ ∈ B := B.mul_mem h1 (hDB d₂ hd₂)
  have hy' : ι x * ((w : Kh) * d₁ * d₂) ∈ B := by
    have e : ι x * ((w : Kh) * d₁ * d₂) = (ι x * w * d₂) * d₁ := by ring
    rw [e]
    exact B.mul_mem h2 (hDB d₁ hd₁)
  obtain ⟨P, hP⟩ := exists_eval₂_eq_of_mem_adjoin ι A v hy
  obtain ⟨P', hP'⟩ := exists_eval₂_eq_of_mem_adjoin ι A v hy'
  have hyR : (w : Kh) * d₁ * d₂ ∈ R := hBR hy
  have hyq : (⟨(w : Kh) * d₁ * d₂, hyR⟩ : R) ∉ 𝔮 := by
    have e : (⟨(w : Kh) * d₁ * d₂, hyR⟩ : R) = w * ⟨d₁, hd₁.2.1⟩ * ⟨d₂, hd₂.2.1⟩ := rfl
    rw [e, Ideal.mul_unit_mem_iff_mem _ hd₂.2.2, Ideal.mul_unit_mem_iff_mem _ hd₁.2.2]
    exact hw
  obtain ⟨a₀, _, b₀, _, hb₀, hx⟩ := hfrac x
  exact exists_eq_div_not_mem_of_eval₂_eq_mul ι A v R hind hιA hvR 𝔮 P P' _ hP x hP' hyR hyq a₀ b₀ hb₀ hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GaussContentFractions
