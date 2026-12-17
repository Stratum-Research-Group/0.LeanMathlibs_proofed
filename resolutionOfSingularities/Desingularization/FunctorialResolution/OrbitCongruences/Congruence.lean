import Desingularization.FunctorialResolution.OrbitCongruences.PairPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.OrbitCongruences

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
variable {κ : Type u} [Field κ] [Algebra k κ]

private lemma sub_mem_span_of_etale {R : Type u} [CommRing R] [Algebra k R] {d : ℕ} (e : Fin d → R)
    (hE : @Algebra.Etale (MvPolynomial (Fin d) k) R _ _ (MvPolynomial.aeval e).toRingHom.toAlgebra)
    (σ σ' : R →ₐ[k] HahnRing κ) (lam : HahnRing κ) (hlam : lam ≠ 0)
    (he : ∀ i, σ (e i) - σ' (e i) ∈ Ideal.span {lam})
    (hres : ∀ c, residue (σ c) = residue (σ' c)) (c : R) : σ c - σ' c ∈ Ideal.span {lam} := by
  letI : Algebra (MvPolynomial (Fin d) k) R := (MvPolynomial.aeval e).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin d) k) R := hE
  let I : Ideal (HahnRing κ) := Ideal.span {lam}
  let f₁ : R →ₐ[k] HahnRing κ ⧸ I := (Ideal.Quotient.mkₐ k I).comp σ
  let f₂ : R →ₐ[k] HahnRing κ ⧸ I := (Ideal.Quotient.mkₐ k I).comp σ'
  have hP : f₂.comp (MvPolynomial.aeval e) = f₁.comp (MvPolynomial.aeval e) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, f₁, f₂, Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr (he i)).symm
  letI : Algebra (MvPolynomial (Fin d) k) (HahnRing κ ⧸ I) :=
    (f₁.toRingHom.comp (algebraMap (MvPolynomial (Fin d) k) R)).toAlgebra
  let g₁ : R →ₐ[MvPolynomial (Fin d) k] HahnRing κ ⧸ I :=
    { f₁.toRingHom with commutes' := fun _ => rfl }
  let g₂ : R →ₐ[MvPolynomial (Fin d) k] HahnRing κ ⧸ I :=
    { f₂.toRingHom with commutes' := fun p => DFunLike.congr_fun hP p }
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := MvPolynomial (Fin d) k) (A := R)
  let J : Ideal (HahnRing κ ⧸ I) := Ideal.span ((fun x => g₁ x - g₂ x) '' (s : Set R))
  have hnil : ∀ x, IsNilpotent (g₁ x - g₂ x) := by
    intro x
    have h0 : residue (σ x - σ' x) = 0 := by
      have h := hres x
      unfold residue at h ⊢
      simp [h]
    have h1 : hahnNorm (σ x - σ' x) < 1 := residue_eq_zero_iff.mp h0
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (TruncatedLifts.norm_pos_of_ne_zero hlam) h1
    refine ⟨n, ?_⟩
    have hmem : (σ x - σ' x) ^ n ∈ I := by
      apply mem_span_of_norm_le hlam
      rw [NormComparison.normMap_pow]
      exact hn.le
    show (Ideal.Quotient.mk I (σ x) - Ideal.Quotient.mk I (σ' x)) ^ n = 0
    rw [← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hJ : IsNilpotent J := by
    have hfg : J.FG := Submodule.fg_span (s.finite_toSet.image _)
    refine (Ideal.FG.isNilpotent_iff_le_nilradical hfg).mpr ?_
    rw [Ideal.span_le]
    rintro _ ⟨x, -, rfl⟩
    exact hnil x
  have H : ∀ x, Ideal.Quotient.mk J (g₁ x) = Ideal.Quotient.mk J (g₂ x) := by
    intro x
    have hle : Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set R) ≤
        AlgHom.equalizer ((Ideal.Quotient.mkₐ (MvPolynomial (Fin d) k) J).comp g₁)
          ((Ideal.Quotient.mkₐ (MvPolynomial (Fin d) k) J).comp g₂) := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨y, hy, rfl⟩)
    have hx : x ∈ Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set R) := by
      rw [hs]; exact Algebra.mem_top
    exact hle hx
  have hg : g₁ = g₂ := Algebra.FormallyUnramified.ext J hJ H
  have hc : Ideal.Quotient.mk I (σ c) = Ideal.Quotient.mk I (σ' c) := DFunLike.congr_fun hg c
  exact Ideal.Quotient.eq.mp hc

lemma congruence_of_distance_le (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (P : Q.FibrePoint (HahnRing κ))
    (hk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c)
    (ht0 : 0 < hahnNorm (S.tValue ξ)) (ht1 : hahnNorm (S.tValue ξ) < 1)
    (hd : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) ≤ hahnNorm (S.tValue ξ) ^ S.M) :
    (∀ c, S.baseMap ξ c - pointAlgHom S P hk c ∈ Ideal.span {S.tValue ξ ^ S.M}) ∧
      (∀ j, S.uValues ξ j - S.jetVectorAt P j ∈ Ideal.span {S.tValue ξ ^ S.M}) := by
  have ht : S.tValue ξ ≠ 0 := by
    intro h
    rw [h, hahnNorm_zero] at ht0
    exact lt_irrefl _ ht0
  rcases Nat.eq_zero_or_pos S.M with hM | hM
  · refine ⟨fun c => ?_, fun j => ?_⟩ <;> simp [hM]
  have hlt : hahnNorm (S.tValue ξ) ^ S.M < 1 := pow_lt_one₀ ht0.le ht1 hM.ne'
  unfold JetSetup.jetDistance at hd
  split_ifs at hd with hres
  · obtain ⟨-, hsec⟩ := hres
    have hcl : ∀ i, S.arcCoordinates ξ i - S.formalPointCoordinates P i ∈
        Ideal.span {S.tValue ξ ^ S.M} := by
      intro i
      apply mem_span_of_norm_le (pow_ne_zero _ ht)
      rw [NormComparison.normMap_pow]
      exact le_trans (le_ciSup (f := fun i => hahnNorm (S.arcCoordinates ξ i - S.formalPointCoordinates P i))
        (Set.finite_range _).bddAbove i) hd
    refine ⟨fun c => ?_, fun j => hcl (Sum.inl j)⟩
    exact sub_mem_span_of_etale S.etaleCoordinates S.etaleCoordinates_etale (S.baseMap ξ)
      (pointAlgHom S P hk) _ (pow_ne_zero _ ht) (fun i => hcl (Sum.inr i)) hsec c
  · exact absurd hd (not_le.mpr hlt)

theorem orbit_congruence : S.CloseJetPointsSameOrbit (κ := κ) := by
  intro ξ P hP hd
  obtain ⟨hk, -, hfu, ht0, ht1⟩ := hP
  obtain ⟨hσ, hu⟩ := congruence_of_distance_le S ξ P hk ht0 ht1 hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hinv, -⟩ := S.quotient
  have hfu' : IsUnit (pointAlgHom S P hk S.f) := hfu
  have hx : ∀ j, S.xValues ξ j - Matrix.vecMul (S.jetVectorAt P) (↑(S.frameMatrix ξ)) j ∈
      Ideal.span {S.tValue ξ ^ S.M} := by
    intro j
    have hxu : S.xValues ξ = Matrix.vecMul (S.uValues ξ) (↑(S.frameMatrix ξ)) := by
      rw [JetSetup.frameCoordinates_eq, Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.vecMul_one]
    rw [hxu, ← Pi.sub_apply, ← Matrix.sub_vecMul]
    simp only [Matrix.vecMul, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (by simpa using hu i)
  have hc : ∀ l, S.constantValues ξ l -
      (↑(S.frameUnit ξ) * invariantEval S.κ S.N (pointAlgHom S P hk) (S.frameMatrix ξ) l) ∈
      Ideal.span {S.tValue ξ ^ S.M} := by
    intro l
    have h1 := coordinateEval_sub_mem S.κ S.N _ _ _ hσ (S.frameMatrix ξ) l
    have e : S.constantValues ξ l = S.coefficientMapValues ξ l + S.tValue ξ ^ S.M * S.aValues ξ l := rfl
    rw [e, JetSetup.coordinateValues_eq]
    have : (↑(S.frameUnit ξ) * invariantEval S.κ S.N (S.baseMap ξ) (S.frameMatrix ξ) l +
        S.tValue ξ ^ S.M * S.aValues ξ l) -
        ↑(S.frameUnit ξ) * invariantEval S.κ S.N (pointAlgHom S P hk) (S.frameMatrix ξ) l =
      ↑(S.frameUnit ξ) * (invariantEval S.κ S.N (S.baseMap ξ) (S.frameMatrix ξ) l -
        invariantEval S.κ S.N (pointAlgHom S P hk) (S.frameMatrix ξ) l) +
        S.tValue ξ ^ S.M * S.aValues ξ l := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1)
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  obtain ⟨tx, htx⟩ := exists_eq_add_smul_of_sub_mem_span hx
  obtain ⟨t₁, ht₁⟩ := exists_eq_add_smul_of_sub_mem_span hc
  refine ⟨(S.frameMatrix ξ)⁻¹, S.frameUnit ξ, t₁, tx, ?_⟩
  rw [action_initialPoint, rep_eval_mulVec_split_v, firstCoordinates_eq_coordinateEval S P hk]
  have hrep : (representationEval S.ρ (S.frameMatrix ξ)⁻¹ 1 1).mulVec
      (invariantEval S.κ S.N (pointAlgHom S P hk) 1) =
      invariantEval S.κ S.N (pointAlgHom S P hk) (S.frameMatrix ξ) := by
    rw [← hinv (HahnRing κ) (pointAlgHom S P hk) 1 (S.frameMatrix ξ)⁻¹ hfu', inv_inv, one_mul]
  rw [hrep, inv_inv, Units.val_one, one_mul]
  funext z
  rcases z with l | (_ | j)
  · simp only [JetSetup.pointValues, Sum.elim_inl]
    rw [ht₁]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp [JetSetup.pointValues]
  · simp only [JetSetup.pointValues, Sum.elim_inr]
    rw [htx]

end

end Desingularization.FunctorialResolution.OrbitCongruences
