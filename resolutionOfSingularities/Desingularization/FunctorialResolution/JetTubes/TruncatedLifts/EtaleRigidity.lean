import Desingularization.FunctorialResolution.FormalTubes.Rigidity.NormBalls
universe u

namespace Desingularization.FunctorialResolution.JetTubes
namespace TruncatedLifts

open MvPolynomial Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.FormalTubes.Rigidity

variable {κ : Type u} [Field κ] {k : Type u} [Field k] [Algebra k κ]

private lemma hahnNorm_pow_eq (x : HahnRing κ) (N : ℕ) : hahnNorm (x ^ N) = hahnNorm x ^ N := by
  induction N with
  | zero => simp [hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

lemma norm_pos_of_ne_zero {x : HahnRing κ} (hx : x ≠ 0) : 0 < hahnNorm x := by
  rw [hahnNorm_of_ne_zero hx]
  exact Real.exp_pos _

private lemma isNilpotent_mk_of_residue_eq_zero {t : HahnRing κ} (ht : t ≠ 0) (j : ℕ) {x : HahnRing κ}
    (hx : residue x = 0) : IsNilpotent (Ideal.Quotient.mk (Ideal.span {t ^ j}) x) := by
  have h1 : hahnNorm x < 1 := residue_eq_zero_iff.mp hx
  have h0 : 0 < hahnNorm (t ^ j) := norm_pos_of_ne_zero (pow_ne_zero j ht)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h0 h1
  refine ⟨N, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    dvd_iff_hahnNorm_le (pow_ne_zero j ht), hahnNorm_pow_eq]
  exact hN.le

theorem congr_of_etale_of_sameResidue {A : Type u} [CommRing A] [Algebra k A] {n : ℕ} (f : Fin n → A)
    (hE : @Algebra.Etale (MvPolynomial (Fin n) k) A _ _ (aeval f).toRingHom.toAlgebra)
    (g₁ g₂ : A →ₐ[k] HahnRing κ) {t : HahnRing κ} (ht : t ≠ 0) (j : ℕ)
    (hf : ∀ i, g₁ (f i) - g₂ (f i) ∈ Ideal.span {t ^ j}) (hres : SameResidues g₁ g₂) (a : A) :
    g₁ a - g₂ a ∈ Ideal.span {t ^ j} := by
  classical
  let _ : Algebra (MvPolynomial (Fin n) k) A := (aeval f).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := hE
  set I : Ideal (HahnRing κ) := Ideal.span {t ^ j}
  let h₁ : A →ₐ[k] HahnRing κ ⧸ I := (Ideal.Quotient.mkₐ k I).comp g₁
  let h₂ : A →ₐ[k] HahnRing κ ⧸ I := (Ideal.Quotient.mkₐ k I).comp g₂
  have hP : h₁.comp (aeval f) = h₂.comp (aeval f) := by
    apply MvPolynomial.algHom_ext
    intro i
    show Ideal.Quotient.mk I (g₁ (aeval f (X i))) = Ideal.Quotient.mk I (g₂ (aeval f (X i)))
    rw [aeval_X]
    exact Ideal.Quotient.eq.mpr (hf i)
  let _ : Algebra (MvPolynomial (Fin n) k) (HahnRing κ ⧸ I) := (h₁.comp (aeval f)).toRingHom.toAlgebra
  let H₁ : A →ₐ[MvPolynomial (Fin n) k] HahnRing κ ⧸ I :=
    { h₁.toRingHom with commutes' := fun _ => rfl }
  let H₂ : A →ₐ[MvPolynomial (Fin n) k] HahnRing κ ⧸ I :=
    { h₂.toRingHom with commutes' := fun p => (DFunLike.congr_fun hP p).symm }
  have hdiff : ∀ b : A, IsNilpotent (H₁ b - H₂ b) := by
    intro b
    have hr : residue (g₁ b - g₂ b) = 0 := by
      have h := residue_add (g₁ b - g₂ b) (g₂ b)
      rw [sub_add_cancel, hres b] at h
      linear_combination -h
    have := isNilpotent_mk_of_residue_eq_zero ht j hr
    rwa [map_sub] at this
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (MvPolynomial (Fin n) k) A).FG)
  let J : Ideal (HahnRing κ ⧸ I) := Ideal.span ((fun b => H₁ b - H₂ b) '' (s : Set A))
  have hJfg : J.FG := ⟨s.image (fun b => H₁ b - H₂ b), by simp [J, Finset.coe_image]⟩
  have hJle : J ≤ nilradical (HahnRing κ ⧸ I) := by
    rw [Ideal.span_le]
    rintro _ ⟨b, -, rfl⟩
    exact hdiff b
  have hJ : IsNilpotent J := (Ideal.FG.isNilpotent_iff_le_nilradical hJfg).mpr hJle
  have hgen : (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) k) J).comp H₁ =
      (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) k) J).comp H₂ := by
    refine AlgHom.ext_of_adjoin_eq_top hs ?_
    intro b hb
    show Ideal.Quotient.mk J (H₁ b) = Ideal.Quotient.mk J (H₂ b)
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨b, hb, rfl⟩)
  have hH : H₁ = H₂ := by
    refine Algebra.FormallyUnramified.ext' (Ideal.Quotient.mk J) ?_ H₁ H₂ ?_
    · rw [Ideal.mk_ker]
      exact hJ
    · intro b
      exact DFunLike.congr_fun hgen b
  have hq : Ideal.Quotient.mk I (g₁ a) = Ideal.Quotient.mk I (g₂ a) := DFunLike.congr_fun hH a
  exact Ideal.Quotient.eq.mp hq

theorem congr_of_sameResidue {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B} {A : Type u}
    [CommRing A] [Algebra k A] (E : EtaleCoordinateChart F A) (g₁ g₂ : A →ₐ[k] HahnRing κ) {t : HahnRing κ} (ht : t ≠ 0)
    (j : ℕ) (hT : g₁ E.parameter - g₂ E.parameter ∈ Ideal.span {t ^ j})
    (hy : ∀ i, g₁ (E.coord i) - g₂ (E.coord i) ∈ Ideal.span {t ^ j})
    (hres : SameResidues g₁ g₂) (a : A) : g₁ a - g₂ a ∈ Ideal.span {t ^ j} := by
  refine congr_of_etale_of_sameResidue (n := E.numCoords + 1) (Fin.cons E.parameter E.coord)
    E.etale_coordinates g₁ g₂ ht j ?_ hres a
  intro i
  cases i using Fin.cases with
  | zero => simpa using hT
  | succ i => simpa using hy i

end TruncatedLifts
end Desingularization.FunctorialResolution.JetTubes
