import Desingularization.FunctorialResolution.JetTubes.JetSetup.JetDistanceBound
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.JetTubes.GroupoidPoints Desingularization.FunctorialResolution.FormalTubes.Rigidity

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {κ : Type u} [Field κ] [Algebra k κ]

theorem residue_eq_and_norm_le_of_jetDistance_le (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (P : Q.FibrePoint (HahnRing κ)) (lam : HahnRing κ) (hl : hahnNorm lam < 1)
    (hd : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) ≤ hahnNorm lam) :
    (∀ c, residue (S.baseMap ξ c) = residue (S.formalPointSectionValues P c)) ∧ ∀ i, hahnNorm (S.arcCoordinates ξ i - S.formalPointCoordinates P i) ≤ hahnNorm lam := by
  unfold jetDistance at hd
  split_ifs at hd with h
  · refine ⟨fun c => h.2 c, fun i => le_trans ?_ hd⟩
    exact le_ciSup (f := fun i => hahnNorm (S.arcCoordinates ξ i - S.formalPointCoordinates P i))
      (Set.finite_range _).bddAbove i
  · exact absurd (lt_of_le_of_lt hd hl) (lt_irrefl 1)

def pointAlgHom (P : Q.FibrePoint (HahnRing κ)) (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) :
    powerSubalgebra k Q.baseIdeal q →ₐ[k] HahnRing κ :=
  { toRingHom := P.eval.comp ((algebraMap A Q.bigradedAlgebra).comp S.jetLift.toRingHom)
    commutes' := fun c => by
      show P.eval (algebraMap A Q.bigradedAlgebra (S.jetLift (algebraMap k _ c))) = _
      rw [AlgHom.commutes]
      exact hPk c }

theorem pointAlgHom_apply (P : Q.FibrePoint (HahnRing κ)) (hPk) (c : powerSubalgebra k Q.baseIdeal q) : S.pointAlgHom P hPk c = S.formalPointSectionValues P c := rfl

private theorem sub_mem_span_of_etale_of_residue_eq {n : ℕ} {B : Type u} [CommRing B] [Algebra k B]
    (f : Fin n → B)
    (hE : letI := (MvPolynomial.aeval (R := k) f).toRingHom.toAlgebra; Algebra.Etale (MvPolynomial (Fin n) k) B)
    (g₁ g₂ : B →ₐ[k] HahnRing κ) (lam : HahnRing κ) (hl0 : lam ≠ 0)
    (hf : ∀ i, g₁ (f i) - g₂ (f i) ∈ Ideal.span {lam}) (hres : ∀ a, residue (g₁ a) = residue (g₂ a)) :
    ∀ a, g₁ a - g₂ a ∈ Ideal.span {lam} := by
  classical
  let _ : Algebra (MvPolynomial (Fin n) k) B := (MvPolynomial.aeval (R := k) f).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) k) B := hE
  let I : Ideal (HahnRing κ) := Ideal.span {lam}
  let π : HahnRing κ →ₐ[k] HahnRing κ ⧸ I := Ideal.Quotient.mkₐ k I
  have hπ : ∀ x y, π x = π y ↔ x - y ∈ I := fun x y => Ideal.Quotient.eq
  let h₁ : B →ₐ[k] HahnRing κ ⧸ I := π.comp g₁
  let h₂ : B →ₐ[k] HahnRing κ ⧸ I := π.comp g₂
  have heval : ∀ (h : B →ₐ[k] HahnRing κ ⧸ I) (p : MvPolynomial (Fin n) k),
      h (algebraMap (MvPolynomial (Fin n) k) B p) = MvPolynomial.aeval (fun i => h (f i)) p := by
    intro h p
    show h (MvPolynomial.aeval f p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hcoord : (fun i => h₁ (f i)) = fun i => h₂ (f i) := by
    funext i
    exact (hπ _ _).mpr (hf i)
  have hpoly : ∀ p, h₁ (algebraMap (MvPolynomial (Fin n) k) B p) = h₂ (algebraMap (MvPolynomial (Fin n) k) B p) := by
    intro p
    rw [heval, heval, hcoord]
  let _ : Algebra (MvPolynomial (Fin n) k) (HahnRing κ ⧸ I) :=
    (h₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) k) B)).toAlgebra
  let H₁ : B →ₐ[MvPolynomial (Fin n) k] HahnRing κ ⧸ I :=
    { h₁.toRingHom with commutes' := fun p => rfl }
  let H₂ : B →ₐ[MvPolynomial (Fin n) k] HahnRing κ ⧸ I :=
    { h₂.toRingHom with commutes' := fun p => (hpoly p).symm }
  have hnil : ∀ a, IsNilpotent (h₁ a - h₂ a) := by
    intro a
    set d := g₁ a - g₂ a with hd
    have hdn : hahnNorm d < 1 := hahnNorm_sub_lt_one_of_residue_eq (hres a)
    have hlpos : 0 < hahnNorm lam :=
      lt_of_le_of_ne (hahnNorm_nonneg lam) (fun h => hl0 (hahnNorm_eq_zero_iff.mp h.symm))
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hlpos hdn
    have hpow : ∀ j : ℕ, hahnNorm (d ^ j) = hahnNorm d ^ j := by
      intro j
      induction j with
      | zero => simp [hahnNorm_one]
      | succ j ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]
    have hmem : d ^ m ∈ I := by
      rw [Ideal.mem_span_singleton]
      exact (dvd_iff_hahnNorm_le hl0).mpr (by rw [hpow]; exact le_of_lt hm)
    refine ⟨m, ?_⟩
    have e : h₁ a - h₂ a = π d := by simp [h₁, h₂, hd, map_sub]
    rw [e, ← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := MvPolynomial (Fin n) k) (A := B)
  let J : Ideal (HahnRing κ ⧸ I) := Ideal.span ((s.image fun a => h₁ a - h₂ a : Finset _) : Set (HahnRing κ ⧸ I))
  have hJ : IsNilpotent J := by
    refine (Ideal.FG.isNilpotent_iff_le_nilradical ⟨_, rfl⟩).mpr ?_
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_coe.mp hx |> Finset.mem_image.mp
    exact mem_nilradical.mpr (hnil a)
  have hJs : (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) k) J).comp H₁ =
      (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) k) J).comp H₂ := by
    refine AlgHom.ext_of_adjoin_eq_top hs ?_
    intro a ha
    show Ideal.Quotient.mk J (h₁ a) = Ideal.Quotient.mk J (h₂ a)
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  have hH : H₁ = H₂ := by
    refine Algebra.FormallyUnramified.ext' (Ideal.Quotient.mk J) (by rwa [Ideal.mk_ker]) H₁ H₂ ?_
    intro x
    exact congrArg (fun φ => φ x) hJs
  intro a
  have := congrArg (fun φ => φ a) hH
  exact (hπ _ _).mp this

theorem sigma_close_of_jetDistance_le (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (P : Q.FibrePoint (HahnRing κ))
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) (lam : HahnRing κ)
    (hl0 : lam ≠ 0) (hl : hahnNorm lam < 1) (hd : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) ≤ hahnNorm lam) :
    ∀ c, S.baseMap ξ c - S.formalPointSectionValues P c ∈ Ideal.span {lam} := by
  have h := S.residue_eq_and_norm_le_of_jetDistance_le ξ P lam hl hd
  have key := sub_mem_span_of_etale_of_residue_eq S.etaleCoordinates S.etaleCoordinates_etale
    (S.baseMap ξ) (S.pointAlgHom P hPk) lam hl0 ?_ ?_
  · intro c
    have hc := key c
    rwa [pointAlgHom_apply] at hc
  · intro i
    rw [Ideal.mem_span_singleton]
    exact (dvd_iff_hahnNorm_le hl0).mpr (h.2 (Sum.inr i))
  · intro a
    rw [pointAlgHom_apply]
    exact h.1 a

theorem coordinates_close_of_jetDistance_le (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (P : Q.FibrePoint (HahnRing κ)) (lam : HahnRing κ) (hl0 : lam ≠ 0) (hl : hahnNorm lam < 1)
    (hd : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) ≤ hahnNorm lam) :
    ∀ j, S.uValues ξ j - S.jetVectorAt P j ∈ Ideal.span {lam} := by
  intro j
  rw [Ideal.mem_span_singleton]
  exact (dvd_iff_hahnNorm_le hl0).mpr ((S.residue_eq_and_norm_le_of_jetDistance_le ξ P lam hl hd).2 (Sum.inl j))

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
