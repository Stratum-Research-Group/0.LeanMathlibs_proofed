import Desingularization.FunctorialResolution.AdicRegularityDescent.AwayPolynomialProperties
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.FormalTubes.AdicApproximation

theorem awayMvPolynomialMap_algebraMap_field {k R R' : Type u} [Field k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] {σZ : Type}
    (f : R →ₐ[k] R') (s : MvPolynomial σZ k) (r : k) :
    awayMvPolynomialMap f s (algebraMap k (AwayMvPolynomial k R σZ s) r) = algebraMap k (AwayMvPolynomial k R' σZ s) r := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial σZ R) (AwayMvPolynomial k R σZ s),
    awayMvPolynomialMap_algebraMap,
    IsScalarTower.algebraMap_apply k (MvPolynomial σZ R') (AwayMvPolynomial k R' σZ s),
    MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, MvPolynomial.map_C]
  congr 2
  exact f.commutes r

section

variable {k : Type u} [Field k] {B₁ A₁ : Type u} [CommRing B₁] [CommRing A₁] [Algebra k B₁] [Algebra k A₁]
  {TB : B₁} {TA : A₁} {c : ℕ}
  (θ : B₁ →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
  {σZ : Type} [Fintype σZ] (s : MvPolynomial σZ k)

noncomputable def pulledBackIdeal (JB : Ideal (AwayMvPolynomial k B₁ σZ s)) : Ideal (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) :=
  (JB.map (awayMvPolynomialMap θ s)).comap (awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s)

theorem toAdicCompletion_modBijective : ∀ n, BijectiveModPower (toAdicCompletion k A₁ c TA : MvPolynomial (Fin c) A₁ →+*
    AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
    (MvPolynomial.C TA) n := by
  intro n
  have hφ : ∀ a, (toAdicCompletion k A₁ c TA : MvPolynomial (Fin c) A₁ →+*
      AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) a =
      algebraMap _ (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) a :=
    fun a => rfl
  have heval : ∀ a, AdicCompletion.evalₐ (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) n
      (algebraMap _ (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) a) =
      Ideal.Quotient.mk (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)} ^ n) a := by
    intro a
    rw [AlgHom.commutes]
    rfl
  refine ⟨fun z => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) n z)
    refine ⟨a, ?_⟩
    have hle : Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)} ^ n ≤
        (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)} ^ n • ⊤ :
          Submodule (MvPolynomial (Fin c) A₁) (MvPolynomial (Fin c) A₁)) := fun x hx => by
      simpa using Submodule.smul_mem_smul hx (Submodule.mem_top (x := (1 : MvPolynomial (Fin c) A₁)))
    have hker : z - algebraMap _ _ a ∈
        (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)} ^ n • ⊤ : Submodule (MvPolynomial (Fin c) A₁)
          (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
        ← AdicCompletion.factor_evalₐ_eq_eval _ _ hle, map_sub, heval, ← ha, sub_self, map_zero]
    simp only [hφ]
    refine Submodule.smul_induction_on (p := fun w => w ∈ Ideal.span
      {algebraMap _ (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
        (MvPolynomial.C TA) ^ n}) hker ?_ ?_
    · intro r hr w _
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
      obtain ⟨q, rfl⟩ := hr
      rw [Algebra.smul_def, map_mul, map_pow, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · intro u v hu hv
      exact Ideal.add_mem _ hu hv
  · simp only [hφ, Ideal.mem_span_singleton] at ha
    obtain ⟨w, hw⟩ := ha
    rw [← map_pow] at hw
    have h := congrArg (AdicCompletion.evalₐ (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) n) hw
    rw [heval, map_mul, heval, (Ideal.Quotient.eq_zero_iff_mem).2
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n), zero_mul] at h
    rw [← Ideal.span_singleton_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).1 h

theorem toAdicCompletion_parameter (hθT : θ TB = algebraMap (MvPolynomial (Fin c) A₁)
    (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
    (MvPolynomial.C TA)) :
    awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
      (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (MvPolynomial.C (MvPolynomial.C TA))) =
    awayMvPolynomialMap θ s (algebraMap (MvPolynomial σZ B₁) (AwayMvPolynomial k B₁ σZ s) (MvPolynomial.C TB)) := by
  rw [awayMvPolynomialMap_algebraMap, awayMvPolynomialMap_algebraMap, MvPolynomial.map_C, MvPolynomial.map_C]
  congr 2
  exact hθT.symm

theorem map_pulledBackIdeal (hθT : θ TB = algebraMap (MvPolynomial (Fin c) A₁)
    (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
    (MvPolynomial.C TA)) (k₀ : ℕ) (JB : Ideal (AwayMvPolynomial k B₁ σZ s))
    (hJB : algebraMap (MvPolynomial σZ B₁) (AwayMvPolynomial k B₁ σZ s) (MvPolynomial.C TB) ^ k₀ ∈ JB) :
    (pulledBackIdeal θ s JB).map (awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s) = JB.map (awayMvPolynomialMap θ s) := by
  refine le_antisymm Ideal.map_comap_le fun yv hy => ?_
  have hpar := toAdicCompletion_parameter θ s hθT
  obtain ⟨a, ha⟩ := (modBijective_awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s (MvPolynomial.C TA)
    toAdicCompletion_modBijective k₀).1 yv
  have hu : awayMvPolynomialMap θ s (algebraMap (MvPolynomial σZ B₁) (AwayMvPolynomial k B₁ σZ s)
      (MvPolynomial.C TB)) ^ k₀ ∈ JB.map (awayMvPolynomialMap θ s) := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hJB
  have hspan : Ideal.span {(awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s
      (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
        (MvPolynomial.C (MvPolynomial.C TA))) ^ k₀)} ≤ JB.map (awayMvPolynomialMap θ s) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, hpar]
    exact hu
  have haJ : a ∈ pulledBackIdeal θ s JB := by
    have h := Ideal.sub_mem _ hy (hspan ha)
    rwa [sub_sub_cancel] at h
  have htJ : awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s
      (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
        (MvPolynomial.C (MvPolynomial.C TA))) ^ k₀ ∈
      (pulledBackIdeal θ s JB).map (awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s) := by
    rw [← map_pow]
    refine Ideal.mem_map_of_mem _ ?_
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_pow, hpar]
    exact hu
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ha
  have hyv : yv = awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s a + w *
      awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s
        (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
          (MvPolynomial.C (MvPolynomial.C TA))) ^ k₀ := by
    rw [hw]
    abel
  rw [hyv]
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ haJ) (Ideal.mul_mem_left _ _ htJ)

theorem pow_parameter_mem_pulledBackIdeal (hθT : θ TB = algebraMap (MvPolynomial (Fin c) A₁)
    (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
    (MvPolynomial.C TA)) (k₀ : ℕ) (JB : Ideal (AwayMvPolynomial k B₁ σZ s))
    (hJB : algebraMap (MvPolynomial σZ B₁) (AwayMvPolynomial k B₁ σZ s) (MvPolynomial.C TB) ^ k₀ ∈ JB) :
    algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
      (MvPolynomial.C (MvPolynomial.C TA)) ^ k₀ ∈ pulledBackIdeal θ s JB := by
  show _ ∈ Ideal.comap _ _
  rw [Ideal.mem_comap, map_pow, toAdicCompletion_parameter θ s hθT, ← map_pow]
  exact Ideal.mem_map_of_mem _ hJB

theorem factor_evalₐ_of_le {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  have h1 : ∀ j, (I ^ j • ⊤ : Submodule R R) ≤ I ^ j := fun j => by
    rw [smul_eq_mul, Ideal.mul_top]
  have ht : AdicCompletion.eval I R m x =
      AdicCompletion.transitionMap I R hmn (AdicCompletion.eval I R n x) := by
    rw [AdicCompletion.coe_eval]
    exact (AdicCompletion.transitionMap_comp_eval_apply I R hmn x).symm
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (h1 n), ← AdicCompletion.factor_eval_eq_evalₐ I x (h1 m), ht]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R n x)
  rw [← hr]
  rfl

theorem exists_adicCompletion_extension {R : Type u} [CommRing R] [Algebra k R]
    {κ : Type u} [Field κ] [Algebra k κ] (g : R →ₐ[k] HahnRing κ) (t : R)
    (hne : g t ≠ 0) (hlt : hahnNorm (g t) < 1) :
    ∃ G : AdicCompletion (Ideal.span {t}) R →ₐ[k] HahnRing κ,
      ∀ x : R, G (algebraMap R _ x) = g x := by
  have : IsAdicComplete (Ideal.span {g t}) (HahnRing κ) :=
    (isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one hne hlt).2
  have hle : ∀ n, (Ideal.span {t}) ^ n ≤ ((Ideal.span {g t}) ^ n).comap (g : R →+* HahnRing κ) := by
    intro n
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_pow]
    exact Ideal.mem_span_singleton_self _
  let f : (n : ℕ) → AdicCompletion (Ideal.span {t}) R →ₐ[k] HahnRing κ ⧸ (Ideal.span {g t}) ^ n :=
    fun n => (Ideal.quotientMapₐ _ g (hle n)).comp
      ((AdicCompletion.evalₐ (Ideal.span {t}) n).restrictScalars k)
  have hf : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hmn)).comp (f n) = f m := by
    intro m n hmn
    ext x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {t}) n x)
    have hm := factor_evalₐ_of_le (Ideal.span {t}) hmn x
    rw [← hr] at hm
    simp only [f, AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← hr, ← hm]
    rfl
  refine ⟨IsAdicComplete.liftAlgHom (Ideal.span {g t}) f hf, fun x => ?_⟩
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {g t})]
  intro n
  rw [smul_eq_mul, Ideal.mul_top, SModEq]
  change Ideal.Quotient.mk (Ideal.span {g t} ^ n) _ = Ideal.Quotient.mk (Ideal.span {g t} ^ n) _
  rw [IsAdicComplete.mk_liftAlgHom]
  simp only [f, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.commutes]
  rfl

theorem exists_awayMvPolynomial_lift {R : Type u} [CommRing R] [Algebra k R] {σ : Type}
    (s₀ : MvPolynomial σ k) {κ : Type u} [Field κ] [Algebra k κ] (ηC : R →ₐ[k] HahnRing κ)
    (v : σ → HahnRing κ)
    (hu : IsUnit (MvPolynomial.eval₂Hom (ηC : R →+* HahnRing κ) v (MvPolynomial.map (algebraMap k R) s₀))) :
    ∃ ζ : AwayMvPolynomial k R σ s₀ →ₐ[k] HahnRing κ,
      ∀ p, ζ (algebraMap (MvPolynomial σ R) _ p) = MvPolynomial.eval₂Hom (ηC : R →+* HahnRing κ) v p := by
  let ζr : AwayMvPolynomial k R σ s₀ →+* HahnRing κ := IsLocalization.Away.lift _ hu
  have hζr : ∀ p, ζr (algebraMap (MvPolynomial σ R) _ p) =
      MvPolynomial.eval₂Hom (ηC : R →+* HahnRing κ) v p := fun p => IsLocalization.lift_eq _ p
  refine ⟨{ ζr with commutes' := fun r => ?_ }, hζr⟩
  show ζr (algebraMap k _ r) = _
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ R) (AwayMvPolynomial k R σ s₀), hζr,
    MvPolynomial.algebraMap_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  exact ηC.commutes r

theorem pulledBackIdeal_norm_eq (hθT : θ TB = algebraMap (MvPolynomial (Fin c) A₁)
    (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
    (MvPolynomial.C TA)) (k₀ : ℕ) (JB : Ideal (AwayMvPolynomial k B₁ σZ s))
    (JFF : Ideal A₁) (hJB : algebraMap (MvPolynomial σZ B₁) (AwayMvPolynomial k B₁ σZ s) (MvPolynomial.C TB) ^ k₀ ∈ JB)
    (hcmp : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] HahnRing κ)
          (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] HahnRing κ)
          (ξ : Localization.Away (MvPolynomial.map (algebraMap k B₁) s) →ₐ[k] HahnRing κ),
          (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
          (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
          (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
          0 < hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
          hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
          setNorm ξ (JB : Set _) = setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
            (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
            (MvPolynomial.C.comp MvPolynomial.C)) : Set _)))
    (κ : Type u) [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (y : HahnArc k κ (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
      (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
        (MvPolynomial.C (MvPolynomial.C TA)))) :
    supNorm y (pulledBackIdeal θ s JB : Set _) = supNorm y ((JFF.map (baseInclusion k A₁ c σZ s)) : Set _) := by
  classical
  let g : MvPolynomial (Fin c) A₁ →ₐ[k] HahnRing κ :=
    y.toAlgHom.comp ((IsScalarTower.toAlgHom k (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
      (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)).comp
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin c) A₁) (MvPolynomial σZ (MvPolynomial (Fin c) A₁))))
  have hg : ∀ x, g x = y.toAlgHom (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
      (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (MvPolynomial.C x)) := fun x => rfl
  obtain ⟨ηC, hηC⟩ := exists_adicCompletion_extension g (MvPolynomial.C TA)
    (by rw [hg]; exact y.parameter_ne_zero) (by rw [hg]; exact y.hahnNorm_parameter_lt_one)
  let v : σZ → HahnRing κ := fun z => y.toAlgHom (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
    (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (MvPolynomial.X z))
  have hcompat : ∀ p : MvPolynomial σZ k,
      MvPolynomial.eval₂Hom (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →+* HahnRing κ) v (MvPolynomial.map (algebraMap k (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))) p) =
        y.toAlgHom (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
          (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        ← MvPolynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
      exact ηC.commutes r
    | add p q hp hq => simp only [RingHom.map_add, map_add y.toAlgHom, hp, hq]
    | mul_X p z hp =>
      simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      rfl
  have hunit : IsUnit (MvPolynomial.eval₂Hom (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →+* HahnRing κ) v
      (MvPolynomial.map (algebraMap k (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))) s)) := by
    rw [hcompat]
    exact (IsLocalization.Away.algebraMap_isUnit _).map y.toAlgHom
  obtain ⟨ζ, hζ⟩ := exists_awayMvPolynomial_lift s ηC v hunit
  let ξ : AwayMvPolynomial k B₁ σZ s →ₐ[k] HahnRing κ :=
    { (ζ : AwayMvPolynomial k (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) σZ s →+* HahnRing κ).comp (awayMvPolynomialMap θ s) with
      commutes' := fun r => by
        show ζ (awayMvPolynomialMap θ s (algebraMap k _ r)) = _
        rw [awayMvPolynomialMap_algebraMap_field]
        exact ζ.commutes r }
  have hξ : ∀ b, ξ b = ζ (awayMvPolynomialMap θ s b) := fun b => rfl
  have hζψ : ∀ a, ζ (awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s a) = y.toAlgHom a := by
    have hext : (ζ : AwayMvPolynomial k (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) σZ s →+* HahnRing κ).comp (awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s) =
        (y.toAlgHom : AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s →+* HahnRing κ) := by
      apply IsLocalization.ringHom_ext
        (Submonoid.powers (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply, RingHom.coe_coe, awayMvPolynomialMap_algebraMap,
          MvPolynomial.map_C, hζ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        exact (hηC x).trans (hg x)
      · intro z
        simp only [RingHom.comp_apply, RingHom.coe_coe, awayMvPolynomialMap_algebraMap,
          MvPolynomial.map_X, hζ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rfl
    exact fun a => DFunLike.congr_fun hext a
  have key := hcmp κ hκ y.toAlgHom ηC ξ (fun x => (hηC x).trans (hg x))
    (fun b => by
      rw [hξ, awayMvPolynomialMap_algebraMap, MvPolynomial.map_C, hζ, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C]
      rfl)
    (fun z => by
      rw [hξ, awayMvPolynomialMap_algebraMap, MvPolynomial.map_X, hζ, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X])
    (by rw [hahnNorm_of_ne_zero y.parameter_ne_zero]; exact Real.exp_pos _)
    y.hahnNorm_parameter_lt_one
  have hmap := map_pulledBackIdeal θ s hθT k₀ JB hJB
  calc supNorm y (pulledBackIdeal θ s JB : Set _)
      = sSup ((fun a => hahnNorm ((ζ : AwayMvPolynomial k (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) σZ s →+* HahnRing κ)
          (awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s a))) '' (pulledBackIdeal θ s JB : Set _)) := by
        show sSup _ = _
        congr 1
        exact Set.image_congr fun a _ => by rw [RingHom.coe_coe, hζψ]
    _ = sSup ((fun x => hahnNorm ((ζ : AwayMvPolynomial k (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) σZ s →+* HahnRing κ) x)) ''
          ((pulledBackIdeal θ s JB).map (awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s) : Set _)) :=
        (sSup_norm_image_map _ _ _).symm
    _ = sSup ((fun x => hahnNorm ((ζ : AwayMvPolynomial k (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) σZ s →+* HahnRing κ) x)) '' (JB.map (awayMvPolynomialMap θ s) : Set _)) := by
        rw [hmap]
    _ = sSup ((fun a => hahnNorm ((ζ : AwayMvPolynomial k (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) σZ s →+* HahnRing κ) (awayMvPolynomialMap θ s a))) '' (JB : Set _)) :=
        sSup_norm_image_map _ _ _
    _ = setNorm ξ (JB : Set _) := rfl
    _ = supNorm y ((JFF.map (baseInclusion k A₁ c σZ s)) : Set _) := key

end

end Desingularization.FunctorialResolution.AdicRegularityDescent
