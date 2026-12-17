import Desingularization.KummerCovers.EtaleLocalizationAway

open MvPolynomial IsLocalRing

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

variable {O B : Type u} [CommRing O] [CommRing B] [Algebra O B]

theorem kummerCover_root_pow {A : Type u} [CommRing A] (d : ℕ) (u : Aˣ) :
    (AdjoinRoot.root (Polynomial.X ^ d - Polynomial.C (u : A))) ^ d = AdjoinRoot.of _ (u : A) := by
  have := AdjoinRoot.eval₂_root (Polynomial.X ^ d - Polynomial.C (u : A))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at this
  exact sub_eq_zero.1 this

theorem chartMap_eq_zero_of_mem_span_modelRel {r s d : ℕ} (a' : Fin r → ℕ) {ϖ : O} (u : Bˣ) (x : Fin r → B) (y : Fin s → B)
    (v : Fin r → (KummerCover d u)ˣ) (hrel : algebraMap O B ϖ = u * ∏ i, x i ^ (d * a' i))
    (hv : ∏ i, (v i : KummerCover d u) ^ a' i = AdjoinRoot.root _) :
    ∀ p ∈ Ideal.span {modelRel s d a' ϖ}, chartMap (algebraMap O B) u x y v p = 0 := by
  intro p hp
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
  rw [map_mul]
  suffices h : chartMap (algebraMap O B) u x y v (modelRel s d a' ϖ) = 0 by rw [h, mul_zero]
  simp only [modelRel, chartMap, map_sub, map_prod, map_pow, coe_eval₂Hom, eval₂_X, eval₂_C, Sum.elim_inl,
    RingHom.comp_apply]
  rw [sub_eq_zero, hrel, map_mul, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, pow_mul, map_pow]
  congr 1
  rw [show (∏ i, ((v i : KummerCover d u) ^ d) ^ a' i) = (∏ i, (v i : KummerCover d u) ^ a' i) ^ d by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => ?_; rw [← pow_mul, ← pow_mul, mul_comm]]
  rw [hv, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.kummerCover_root_pow]

theorem finiteType_chartHom [Algebra.FiniteType O B] {r s d : ℕ} (hd : 0 < d) (a' : Fin r → ℕ) {ϖ : O} (u : Bˣ)
    (x : Fin r → B) (y : Fin s → B) (v : Fin r → (KummerCover d u)ˣ)
    (hφ : ∀ p ∈ Ideal.span {modelRel s d a' ϖ}, chartMap (algebraMap O B) u x y v p = 0) :
    letI := (chartHom a' ϖ u x y v hφ).toAlgebra
    Algebra.FiniteType (ModelRing O r s d a' ϖ) (KummerCover d u) := by
  letI := (chartHom a' ϖ u x y v hφ).toAlgebra
  have hOP : IsScalarTower O (ModelRing O r s d a' ϖ) (KummerCover d u) := by
    refine IsScalarTower.of_algebraMap_eq fun o => ?_
    show _ = chartHom a' ϖ u x y v hφ (Ideal.Quotient.mk _ (C o))
    simp [chartHom, chartMap, IsScalarTower.algebraMap_apply O B (KummerCover d u)]
  have hmon : (Polynomial.X ^ d - Polynomial.C (u : B)).Monic := Polynomial.monic_X_pow_sub_C _ hd.ne'
  have : Module.Finite B (KummerCover d u) := (AdjoinRoot.powerBasis' hmon).finite
  have : Algebra.FiniteType O (KummerCover d u) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact Algebra.FiniteType.of_restrictScalars_finiteType O _ _

theorem exists_chartData_localizationAway [IsDomain O] [IsDiscreteValuationRing O] [Algebra.FiniteType O B]
    {r t e d : ℕ} (hr : 0 < r) (hd : 0 < d) (a' : Fin r → ℕ) (ha : ∀ i, 0 < a' i) {m : ℕ}
    (hdiv : ∀ i, d * a' i ∣ m) (hcop : ∃ c : Fin r → ℤ, ∑ i, c i * (a' i : ℤ) = 1)
    {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) (u : Bˣ) (x : Fin r → B) (yp : Fin t → B) (z : Fin e → B)
    (v : Fin r → (KummerCover d u)ˣ) (hrel : algebraMap O B ϖ = u * ∏ i, x i ^ (d * a' i))
    (hv : ∏ i, (v i : KummerCover d u) ^ a' i = AdjoinRoot.root _)
    (hchar : ∀ n : ℕ, n ≠ 0 → IsUnit (n : O)) (𝔭 : Ideal B) [𝔭.IsPrime]
    (hmax : Ideal.map (algebraMap B (Localization.AtPrime 𝔭)) (Ideal.span (Set.range x ∪ Set.range yp)) =
      maximalIdeal _)
    (hdim : ((r + t : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime 𝔭))
    (hind : ∀ p : MvPolynomial (Fin e) O, aeval z p ∈ 𝔭 → ∀ c, p.coeff c ∈ maximalIdeal O)
    (halg : ∀ b : B, ∃ (n : ℕ) (c : Fin (n + 1) → MvPolynomial (Fin e) O), aeval z (c (Fin.last n)) ∉ 𝔭 ∧
      ∑ k, aeval z (c k) * b ^ (k : ℕ) ∈ 𝔭) :
    ∃ g ∉ 𝔭, ∀ (B' : Type u) [CommRing B'] [Algebra B B'] [IsLocalization.Away g B'] [Algebra O B']
      [IsScalarTower O B B'], ∃ (u' : B'ˣ) (v' : Fin r → (KummerCover d u')ˣ),
        ChartData (algebraMap O B') ϖ m a' u' (fun i => algebraMap B B' (x i))
          (fun j => algebraMap B B' (Fin.append yp z j)) v' := by
  have hφ := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMap_eq_zero_of_mem_span_modelRel (s := t + e) a' u x (Fin.append yp z) v hrel hv
  letI := (chartHom a' ϖ u x (Fin.append yp z) v hφ).toAlgebra
  have hft := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.finiteType_chartHom hd a' u x (Fin.append yp z) v hφ
  have : Algebra.FinitePresentation (ModelRing O r (t + e) d a' ϖ) (KummerCover d u) :=
    Algebra.FinitePresentation.of_finiteType.1 hft
  have hmon : (Polynomial.X ^ d - Polynomial.C (u : B)).Monic := Polynomial.monic_X_pow_sub_C _ hd.ne'
  have : Module.Finite B (KummerCover d u) := (AdjoinRoot.powerBasis' hmon).finite
  have : Algebra.IsIntegral B (KummerCover d u) := Algebra.IsIntegral.of_finite B _
  have hpt : ∀ (Q : Ideal (KummerCover d u)) [Q.IsPrime], Q.comap (algebraMap B (KummerCover d u)) = 𝔭 →
      Algebra.IsEtaleAt (ModelRing O r (t + e) d a' ϖ) Q :=
    fun Q _ hQ => Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isEtaleAt_chartHom hr hd a' ha hϖ u x yp z v hφ hchar 𝔭 hmax hdim hind halg Q hQ
  obtain ⟨g, hg𝔭, hg⟩ := exists_etale_basicOpen (ModelRing O r (t + e) d a' ϖ) 𝔭 hpt
  refine ⟨g, hg𝔭, fun B' _ _ _ _ _ => ?_⟩
  set f : Polynomial B := Polynomial.X ^ d - Polynomial.C (u : B) with hfdef
  set u' : B'ˣ := Units.map (algebraMap B B' : B →* B') u with hu'
  have hfeq : f.map (algebraMap B B') = Polynomial.X ^ d - Polynomial.C (u' : B') := by
    simp [f, u']
  let E : AdjoinRoot (f.map (algebraMap B B')) ≃ₐ[B'] KummerCover d u' :=
    AdjoinRoot.algEquivOfEq B' _ _ hfeq
  have hEof : ∀ b : B', E (AdjoinRoot.of _ b) = AdjoinRoot.of _ b := fun b => by
    rw [← AdjoinRoot.algebraMap_eq, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
  let ψ : KummerCover d u →+* KummerCover d u' := E.toRingEquiv.toRingHom.comp (adjoinRootMap (B' := B') f)
  have hψof : ∀ b : B, ψ (AdjoinRoot.of _ b) = AdjoinRoot.of _ (algebraMap B B' b) := fun b => by
    show E (AdjoinRoot.map (algebraMap B B') f _ dvd_rfl (AdjoinRoot.of f b)) = _
    rw [AdjoinRoot.map_of, hEof]
  have hψroot : ψ (AdjoinRoot.root _) = AdjoinRoot.root _ := by
    show E (AdjoinRoot.map (algebraMap B B') f _ dvd_rfl (AdjoinRoot.root f)) = _
    rw [AdjoinRoot.map_root]
    exact AdjoinRoot.algEquivOfEq_root _ _ _
  let v' : Fin r → (KummerCover d u')ˣ := fun i => Units.map (ψ : KummerCover d u →* KummerCover d u') (v i)
  have hrel' : algebraMap O B' ϖ = u' * ∏ i, algebraMap B B' (x i) ^ (d * a' i) := by
    rw [IsScalarTower.algebraMap_apply O B B', hrel, map_mul, map_prod]
    simp [u', map_pow]
  have hv' : ∏ i, (v' i : KummerCover d u') ^ a' i = AdjoinRoot.root _ := by
    simp only [v', Units.coe_map, MonoidHom.coe_coe]
    rw [← hψroot, ← hv, map_prod]
    simp [map_pow]
  refine ⟨u', v', hr, hd, fun i => ⟨ha i, hdiv i⟩, hcop, hrel', hv', ?_⟩
  have hφ' := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMap_eq_zero_of_mem_span_modelRel (s := t + e) a' u' (fun i => algebraMap B B' (x i))
    (fun j => algebraMap B B' (Fin.append yp z j)) v' hrel' hv'
  refine ⟨hφ', ?_⟩
  have hcomp : Ideal.Quotient.lift _ (chartMap (algebraMap O B') u' (fun i => algebraMap B B' (x i))
      (fun j => algebraMap B B' (Fin.append yp z j)) v') hφ' = ψ.comp (chartHom a' ϖ u x (Fin.append yp z) v hφ) := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun o => ?_) (fun j => ?_))
    · simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, chartHom, chartMap, coe_eval₂Hom, eval₂_C]
      rw [hψof, ← IsScalarTower.algebraMap_apply]
    · rcases j with i | j
      · simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, chartHom, chartMap, coe_eval₂Hom, eval₂_X,
          Sum.elim_inl, map_mul, hψof, v', Units.coe_map, MonoidHom.coe_coe]
      · simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, chartHom, chartMap, coe_eval₂Hom, eval₂_X,
          Sum.elim_inr, hψof]
  rw [hcomp]

  letI : Algebra (KummerCover d u) (AdjoinRoot (f.map (algebraMap B B'))) := (adjoinRootMap (B' := B') f).toAlgebra
  have hloc : IsLocalization.Away (AdjoinRoot.of f g) (AdjoinRoot (f.map (algebraMap B B'))) :=
    adjoinRoot_isLocalizationAway g hmon
  letI : Algebra (ModelRing O r (t + e) d a' ϖ) (AdjoinRoot (f.map (algebraMap B B'))) :=
    ((adjoinRootMap (B' := B') f).comp (chartHom a' ϖ u x (Fin.append yp z) v hφ)).toAlgebra
  have : IsScalarTower (ModelRing O r (t + e) d a' ϖ) (KummerCover d u) (AdjoinRoot (f.map (algebraMap B B'))) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hEt : Algebra.Etale (ModelRing O r (t + e) d a' ϖ) (AdjoinRoot (f.map (algebraMap B B'))) :=
    etale_of_etaleAt_away (AdjoinRoot.of f g) fun Q _ hQ => hg Q hQ
  letI : Algebra (ModelRing O r (t + e) d a' ϖ) (KummerCover d u') :=
    (ψ.comp (chartHom a' ϖ u x (Fin.append yp z) v hφ)).toAlgebra
  let e' : AdjoinRoot (f.map (algebraMap B B')) ≃ₐ[ModelRing O r (t + e) d a' ϖ] KummerCover d u' :=
    AlgEquiv.ofRingEquiv (f := E.toRingEquiv) fun _ => rfl
  have : Algebra.FormallyEtale (ModelRing O r (t + e) d a' ϖ) (KummerCover d u') := Algebra.FormallyEtale.of_equiv e'
  have : Algebra.FinitePresentation (ModelRing O r (t + e) d a' ϖ) (KummerCover d u') :=
    Algebra.FinitePresentation.equiv e'
  exact Algebra.Etale.mk

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
