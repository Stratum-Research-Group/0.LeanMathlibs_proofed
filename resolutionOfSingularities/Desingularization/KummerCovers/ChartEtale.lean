import Desingularization.KummerCovers.MonomialModelRing
import Desingularization.KummerCovers.AlgebraicResidueField

open MvPolynomial IsLocalRing

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

attribute [local instance] Localization.AtPrime.algebraOfLiesOver

variable {O B : Type u} [CommRing O] [CommRing B] [Algebra O B]

theorem ringKrullDim_le_kummerCover [IsNoetherianRing B] {d : ℕ} (hd : 0 < d) (u : Bˣ) (Q : Ideal (KummerCover d u))
    [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime (Q.comap (algebraMap B (KummerCover d u)))) ≤
      ringKrullDim (Localization.AtPrime Q) := by
  have hmon : (Polynomial.X ^ d - Polynomial.C (u : B)).Monic := Polynomial.monic_X_pow_sub_C _ hd.ne'
  have : Module.Free B (KummerCover d u) := Module.Free.of_basis (AdjoinRoot.powerBasis' hmon).basis
  have : Module.Finite B (KummerCover d u) := (AdjoinRoot.powerBasis' hmon).finite
  have : IsNoetherianRing (KummerCover d u) := Algebra.FiniteType.isNoetherianRing B _
  have : Q.LiesOver (Q.comap (algebraMap B (KummerCover d u))) := ⟨rfl⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q.comap (algebraMap B (KummerCover d u))),
    IsLocalization.AtPrime.ringKrullDim_eq_height Q,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.comap (algebraMap B (KummerCover d u))) Q]
  exact_mod_cast le_self_add

theorem isEtaleAt_chartHom [IsDomain O] [IsDiscreteValuationRing O] [Algebra.FiniteType O B]
    {r t e d : ℕ} (hr : 0 < r) (hd : 0 < d) (a' : Fin r → ℕ) (ha : ∀ i, 0 < a' i)
    {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) (u : Bˣ) (x : Fin r → B) (yp : Fin t → B) (z : Fin e → B)
    (v : Fin r → (KummerCover d u)ˣ)
    (hφ : ∀ p ∈ Ideal.span {modelRel (t + e) d a' ϖ}, chartMap (algebraMap O B) u x (Fin.append yp z) v p = 0)
    (hchar : ∀ n : ℕ, n ≠ 0 → IsUnit (n : O))
    (𝔭 : Ideal B) [𝔭.IsPrime]
    (hmax : Ideal.map (algebraMap B (Localization.AtPrime 𝔭)) (Ideal.span (Set.range x ∪ Set.range yp)) =
      maximalIdeal _)
    (hdim : ((r + t : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime 𝔭))
    (hind : ∀ p : MvPolynomial (Fin e) O, aeval z p ∈ 𝔭 → ∀ c, p.coeff c ∈ maximalIdeal O)
    (halg : ∀ b : B, ∃ (n : ℕ) (c : Fin (n + 1) → MvPolynomial (Fin e) O), aeval z (c (Fin.last n)) ∉ 𝔭 ∧
      ∑ k, aeval z (c k) * b ^ (k : ℕ) ∈ 𝔭)
    (Q : Ideal (KummerCover d u)) [Q.IsPrime] (hQ : Q.comap (algebraMap B (KummerCover d u)) = 𝔭) :
    letI := (chartHom a' ϖ u x (Fin.append yp z) v hφ).toAlgebra
    Algebra.IsEtaleAt (ModelRing O r (t + e) d a' ϖ) Q := by
  subst hQ
  letI := (chartHom a' ϖ u x (Fin.append yp z) v hφ).toAlgebra
  have hxy : ∀ b ∈ Set.range x ∪ Set.range yp, b ∈ Q.comap (algebraMap B (KummerCover d u)) := by
    intro b hb
    have : algebraMap B (Localization.AtPrime (Q.comap (algebraMap B (KummerCover d u)))) b ∈ maximalIdeal _ := by
      rw [← hmax]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span hb)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).1 this
  have hx : ∀ i, x i ∈ Q.comap (algebraMap B (KummerCover d u)) := fun i => hxy _ (Or.inl ⟨i, rfl⟩)
  have hy : ∀ j, yp j ∈ Q.comap (algebraMap B (KummerCover d u)) := fun j => hxy _ (Or.inr ⟨j, rfl⟩)
  have hcomap := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.comap_chartHom_eq_span_paramGens hr a' ha hd hϖ u x yp z v hφ _ hx hy hind Q rfl
  have hOP : IsScalarTower O (ModelRing O r (t + e) d a' ϖ) (KummerCover d u) := by
    refine IsScalarTower.of_algebraMap_eq fun o => ?_
    show _ = chartHom a' ϖ u x (Fin.append yp z) v hφ (Ideal.Quotient.mk _ (C o))
    simp [chartHom, chartMap, IsScalarTower.algebraMap_apply O B (KummerCover d u)]
  have hmon : (Polynomial.X ^ d - Polynomial.C (u : B)).Monic := Polynomial.monic_X_pow_sub_C _ hd.ne'
  have : Module.Finite B (KummerCover d u) := (AdjoinRoot.powerBasis' hmon).finite
  have : Algebra.FiniteType O (KummerCover d u) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Algebra.FiniteType (ModelRing O r (t + e) d a' ϖ) (KummerCover d u) :=
    Algebra.FiniteType.of_restrictScalars_finiteType O _ _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have : Algebra.IsUnramifiedAt (ModelRing O r (t + e) d a' ϖ) Q := by
    set P := ModelRing O r (t + e) d a' ϖ
    set p := Q.comap (algebraMap P (KummerCover d u)) with hpdef
    have : Q.LiesOver p := ⟨rfl⟩
    have hdB : IsUnit (d : B) := by
      have := (hchar d hd.ne').map (algebraMap O B); simpa using this
    have hBet : Algebra.Etale B (KummerCover d u) := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.etale_kummerCover hd hdB u
    rw [Algebra.isUnramifiedAt_iff_map_eq P p Q]
    refine ⟨?_, ?_⟩
    · have hcz : CharZero p.ResidueField := charZero_of_inj_zero fun n hn => by
        by_contra h0
        have hu : IsUnit (n : P) := by
          have := (hchar n h0).map (algebraMap O P); simpa using this
        have : IsUnit (n : p.ResidueField) := by
          have := hu.map (algebraMap P p.ResidueField); simpa using this
        exact this.ne_zero hn
      have hB : ∀ b : B, IsIntegral p.ResidueField
          (algebraMap (KummerCover d u) Q.ResidueField (AdjoinRoot.of _ b)) := by
        intro b
        obtain ⟨n, c, hc, hsum⟩ := halg b
        let c' : Fin (n + 1) → P := fun k =>
          Ideal.Quotient.mk _ (rename (fun k => (Sum.inr (Fin.natAdd t k) : Fin r ⊕ Fin (t + e))) (c k))
        have hc' : ∀ k, algebraMap P (KummerCover d u) (c' k) = AdjoinRoot.of _ (aeval z (c k)) := fun k => by
          show chartHom a' ϖ u x (Fin.append yp z) v hφ (Ideal.Quotient.mk _ _) = _
          rw [chartHom, Ideal.Quotient.lift_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMap_rename_natAdd]
        refine (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isAlgebraic_residueField_of_poly p Q c' ?_ ?_).isIntegral
        · rw [hpdef, Ideal.mem_comap, hc']; exact hc
        · simp only [hc']
          have : ∑ k : Fin (n + 1), AdjoinRoot.of (Polynomial.X ^ d - Polynomial.C (u : B)) (aeval z (c k)) *
              AdjoinRoot.of (Polynomial.X ^ d - Polynomial.C (u : B)) b ^ (k : ℕ) =
              AdjoinRoot.of _ (∑ k : Fin (n + 1), aeval z (c k) * b ^ (k : ℕ)) := by
            simp only [map_sum, map_mul, map_pow]
          rw [this, ← AdjoinRoot.algebraMap_eq, ← Ideal.mem_comap]
          exact hsum
      have hroot : IsIntegral p.ResidueField
          (algebraMap (KummerCover d u) Q.ResidueField (AdjoinRoot.root _)) := by
        refine IsIntegral.of_pow hd ?_
        rw [← map_pow]
        have h : AdjoinRoot.root (Polynomial.X ^ d - Polynomial.C (u : B)) ^ d = AdjoinRoot.of _ (u : B) := by
          have := AdjoinRoot.eval₂_root (Polynomial.X ^ d - Polynomial.C (u : B))
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at this
          exact sub_eq_zero.1 this
        rw [h]; exact hB _
      have hall : ∀ a : KummerCover d u, IsIntegral p.ResidueField (algebraMap (KummerCover d u) Q.ResidueField a) := by
        intro a
        induction a using AdjoinRoot.induction_on with
        | ih f =>
          rw [← AdjoinRoot.aeval_eq]
          induction f using Polynomial.induction_on with
          | C b => rw [Polynomial.aeval_C]; exact hB b
          | add f g hf hg => rw [map_add, map_add]; exact hf.add hg
          | monomial n b hb =>
            rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, map_mul]
            exact hb.mul hroot
      have : Algebra.IsAlgebraic p.ResidueField Q.ResidueField :=
        Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isAlgebraic_residueField p Q fun a => (hall a).isAlgebraic
      exact Algebra.IsAlgebraic.isSeparable_of_perfectField
    · set L := Localization.AtPrime Q
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro q hq
        rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply P (KummerCover d u) L]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q _).2 hq
      · set 𝔭' := Q.comap (algebraMap B (KummerCover d u))
        have : Q.LiesOver 𝔭' := ⟨rfl⟩
        have hun : Algebra.FormallyUnramified B L := by
          have : Algebra.FormallyUnramified (KummerCover d u) L :=
            Algebra.FormallyUnramified.of_isLocalization Q.primeCompl
          exact Algebra.FormallyUnramified.comp B (KummerCover d u) L
        have hmB := ((Algebra.isUnramifiedAt_iff_map_eq B 𝔭' Q).1 hun).2
        rw [← hmB]
        let τ := Localization.localRingHom 𝔭' Q (algebraMap B (KummerCover d u)) rfl
        have hτ : τ.comp (algebraMap B (Localization.AtPrime 𝔭')) = algebraMap B L := by
          ext b
          simp only [RingHom.comp_apply, τ, Localization.localRingHom_to_map,
            IsScalarTower.algebraMap_apply B (KummerCover d u) L]
          rfl
        have h1 : Ideal.map (algebraMap B L) 𝔭' =
            Ideal.map (algebraMap B L) (Ideal.span (Set.range x ∪ Set.range yp)) := by
          rw [← hτ, ← Ideal.map_map, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal, hmax]
        rw [h1, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        have hpX : ∀ i, (Ideal.Quotient.mk _ (X (Sum.inl i)) : P) ∈ p := fun i => by
          show _ ∈ Ideal.comap (chartHom a' ϖ u x (Fin.append yp z) v hφ) Q
          rw [hcomap]; exact Ideal.subset_span ⟨Fin.castAdd t i, by simp [paramGens]⟩
        have hpY : ∀ j, (Ideal.Quotient.mk _ (X (Sum.inr (Fin.castAdd e j))) : P) ∈ p := fun j => by
          show _ ∈ Ideal.comap (chartHom a' ϖ u x (Fin.append yp z) v hφ) Q
          rw [hcomap]; exact Ideal.subset_span ⟨Fin.natAdd r j, by simp [paramGens]⟩
        rcases hb with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · have e1 : algebraMap P (KummerCover d u) (Ideal.Quotient.mk _ (X (Sum.inl i))) =
              (v i : KummerCover d u) * AdjoinRoot.of _ (x i) := by
            show chartHom a' ϖ u x (Fin.append yp z) v hφ (Ideal.Quotient.mk _ _) = _
            simp [chartHom, chartMap]
          have e2 : algebraMap B L (x i) = algebraMap (KummerCover d u) L ((v i)⁻¹ : (KummerCover d u)ˣ) *
              algebraMap P L (Ideal.Quotient.mk _ (X (Sum.inl i))) := by
            rw [IsScalarTower.algebraMap_apply P (KummerCover d u) L, e1, ← map_mul, ← mul_assoc,
              Units.inv_mul, one_mul, IsScalarTower.algebraMap_apply B (KummerCover d u) L]
            rfl
          rw [SetLike.mem_coe, e2]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hpX i))
        · have e1 : algebraMap P (KummerCover d u) (Ideal.Quotient.mk _ (X (Sum.inr (Fin.castAdd e j)))) =
              AdjoinRoot.of _ (yp j) := by
            show chartHom a' ϖ u x (Fin.append yp z) v hφ (Ideal.Quotient.mk _ _) = _
            simp [chartHom, chartMap]
          have e2 : algebraMap B L (yp j) = algebraMap P L (Ideal.Quotient.mk _ (X (Sum.inr (Fin.castAdd e j)))) := by
            rw [IsScalarTower.algebraMap_apply P (KummerCover d u) L, e1,
              IsScalarTower.algebraMap_apply B (KummerCover d u) L]
            rfl
          rw [SetLike.mem_coe, e2]
          exact Ideal.mem_map_of_mem _ (hpY j)
  exact isEtaleAt_of_dim Q (r + t) (paramGens O a' ϖ) hcomap.symm (hdim.trans (ringKrullDim_le_kummerCover hd u Q))

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
