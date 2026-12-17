import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJetConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.ChartEmbedding
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

private lemma finiteType_polynomialAlgebraOf_chart {k A K : Type u} [Field k] [CommRing A] [CommRing K]
    [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] (Q : BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (T : Q.Chart h₁ h₂) :
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI : Algebra (Polynomial k) (Q.Chart h₁ h₂) := polynomialAlgebraOf T
    Algebra.FiniteType (Polynomial k) (Q.Chart h₁ h₂) := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra (Polynomial k) (Q.Chart h₁ h₂) := polynomialAlgebraOf T
  haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
  haveI : Algebra.FinitePresentation Q.bigradedAlgebra (Q.Chart h₁ h₂) :=
    IsLocalization.Away.finitePresentation (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)
  haveI : Algebra.FiniteType Q.bigradedAlgebra (Q.Chart h₁ h₂) := inferInstance
  haveI : Algebra.FiniteType A (Q.Chart h₁ h₂) :=
    Algebra.FiniteType.trans (S := Q.bigradedAlgebra) inferInstance inferInstance
  haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI : IsScalarTower k (Polynomial k) (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = Polynomial.aeval T (Polynomial.C c)
    rw [Polynomial.aeval_C])
  exact Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) (Q.Chart h₁ h₂)

open Polynomial ChartEmbedding in
theorem exists_chart_embedding_data : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.EmbeddingGeneration := by
  unfold EmbeddingGeneration
  intro k _ p _ _ _ A K _ _ _ _ _ _ _ Q 𝔞 a b e m d t ha hb hR hP hS hE hm1 hm2 κ J w hJ hPres σ hσ Dij hD hFG
  have hlev : Q.baseIdeal ^ m ≤ Q.baseIdeal := Ideal.pow_le_self (by omega)
  refine ⟨fun i j a' b' hi hj => ?_, ?_⟩
  · intro h₁ h₂ φ₀ xf
    obtain ⟨hsm, hrk, hle⟩ := hD i j a' b' hi hj
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    have hFT := finiteType_polynomialAlgebraOf_chart (k := k) Q hFG h₁ h₂ (Q.chartParameter h₁ h₂)
    obtain ⟨N, hN⟩ := pow_mem_fittingIdeal_of_fibres (k := k) (Q.chartParameter h₁ h₂) (Dij i j) hFT hrk
    let F : GenericallySmoothFamily k (Q.Chart h₁ h₂) :=
      ⟨Q.chartParameter h₁ h₂, Dij i j, N, isReduced_chart Q h₁ h₂,
        rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁ h₂, hFT, hsm, hrk, hN⟩
    have hw : ∀ l, w l ∈ Q.piece (J.degree l) := hJ.1
    letI : Algebra k (Localization.Away xf) :=
      ((algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)).comp
        (MvPolynomial.C.comp (algebraMap k (powerSubalgebra k Q.baseIdeal (p ^ e))))).toAlgebra
    
    haveI := hP
    let τ : Fin d → powerSubalgebra k Q.baseIdeal (p ^ e) := fun i' =>
      ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) (t i')⟩
    have hτ : (MvPolynomial.aeval τ : MvPolynomial (Fin d) k →ₐ[k] powerSubalgebra k Q.baseIdeal (p ^ e)).Etale :=
      etale_aeval_frobeniusPowerSubalgebra k p A Q.baseIdeal d t e hE
    let par : Localization.Away xf :=
      algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf) (MvPolynomial.X none)
    let coord : Fin (J.rank + d) → Localization.Away xf := fun l =>
      algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)
        (Fin.append (fun l' => MvPolynomial.X (some l')) (fun i' => MvPolynomial.C (τ i')) l)
    have hEt : @Algebra.Etale (MvPolynomial (Fin (J.rank + d + 1)) k) (Localization.Away xf) _ _
        (MvPolynomial.aeval (Fin.cons par coord : Fin (J.rank + d + 1) → Localization.Away xf)).toAlgebra :=
      etale_localization_polynomial_chart J.rank d τ hτ i j
    obtain ⟨δ, hδ⟩ := exists_dual_derivations_of_etale (k := k) (J.rank + d + 1)
      (Fin.cons par coord : Fin (J.rank + d + 1) → Localization.Away xf) hEt
    have hmapAway : ∀ x, chartPolynomialMapAway σ.toRingHom w J.degree hw h₁ h₂ hi hj
        (algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf) x) = φ₀ x :=
      fun x => chartPolynomialMapAway_algebraMap σ.toRingHom w J.degree hw h₁ h₂ hi hj x
    let ρ : Localization.Away xf →ₐ[k] Q.Chart h₁ h₂ :=
      { chartPolynomialMapAway σ.toRingHom w J.degree hw h₁ h₂ hi hj with
        commutes' := fun c => by
          change chartPolynomialMapAway σ.toRingHom w J.degree hw h₁ h₂ hi hj
              (algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)
                (MvPolynomial.C (algebraMap k (powerSubalgebra k Q.baseIdeal (p ^ e)) c))) =
            algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)
          rw [hmapAway, chartPolynomialEval_C]
          exact congrArg (algebraMap A (Q.Chart h₁ h₂)) (σ.commutes c) }
    have hρ : ∀ x, ρ (algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf) x) =
        φ₀ x := hmapAway
    
    have hsurj : ∀ s : Q.bigradedAlgebra, ∃ f, algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s - φ₀ f ∈
        Ideal.span {Q.chartParameter h₁ h₂} := by
      refine exists_polynomial_sub_mem hJ σ.toRingHom hσ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) φ₀
        (fun c => ?_) (fun l => chartPolynomialEval_X_some σ.toRingHom w J.degree hw h₁ h₂ l) _
        (fun x hx => ?_) hPres
      · rw [chartPolynomialEval_C, ← IsScalarTower.algebraMap_apply]
      · rw [← IsScalarTower.algebraMap_apply, ← map_centerIdeal_reesChart_eq_span_exceptionalGenerator h₁ h₂ hR]
        exact Ideal.mem_map_of_mem _ (hlev hx)
    let E : EtaleCoordinateChart F (Localization.Away xf) :=
      { parameter := par
        numCoords := J.rank + d
        coord := coord
        derivation := fun l => δ l.succ
        restriction := ρ
        etale_coordinates := hEt
        derivation_parameter := fun l => by
          have := hδ l.succ 0
          rw [if_neg (Fin.succ_ne_zero l).symm] at this
          simpa using this
        derivation_coord := fun l l' => by
          have := hδ l.succ l'.succ
          simpa [Fin.succ_inj] using this
        restriction_parameter := by
          change ρ par = Q.chartParameter h₁ h₂
          rw [hρ]
          exact chartPolynomialEval_X_none σ.toRingHom w J.degree hw h₁ h₂
        surjective_mod_parameter :=
          chartPolynomialMapAway_surjective_mod σ.toRingHom w J.degree hw h₁ h₂ hi hj _ hsurj
        relativeDimension_le_numCoords := hle }
    exact ⟨F, E, rfl, rfl, rfl, hρ, rfl, fun l => rfl⟩
  · intro Λ _ P hP0
    have hzero : ∀ x ∈ Q.baseIdeal ^ m, P.eval (algebraMap A Q.bigradedAlgebra x) = 0 := fun x hx =>
      eval_algebraMap_eq_zero_of_mem Q 𝔞 a b ha hb hR P hP0 x (hlev hx)
    obtain ⟨n, n', m₁, m₂, g₁, g₂, hu⟩ := P.eval_spec
    have hne₁ : P.eval (Q.generator g₁) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hu
      exact not_isUnit_zero hu
    have hne₂ : P.eval (Q.generator g₂) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hu
      exact not_isUnit_zero hu
    obtain ⟨i, ⟨hi2, hi1⟩, hgi⟩ := exists_jetGenerator_ne_zero hJ hPres P.eval hzero
      (fun ν => ν.2 = 0 ∧ ν.1 ≠ 0) (fun h => h.2 rfl)
      (fun x y hxy => by simp only [Prod.fst_add, Prod.snd_add] at hxy; omega) g₁ ⟨rfl, by omega⟩ hne₁
    obtain ⟨j, ⟨hj1, hj2⟩, hgj⟩ := exists_jetGenerator_ne_zero hJ hPres P.eval hzero
      (fun ν => ν.1 = 0 ∧ ν.2 ≠ 0) (fun h => h.2 rfl)
      (fun x y hxy => by simp only [Prod.fst_add, Prod.snd_add] at hxy; omega) g₂ ⟨rfl, by omega⟩ hne₂
    have hi : J.degree i = ((J.degree i).1 - 1 + 1, 0) := Prod.ext (by simp only; omega) hi2
    have hj : J.degree j = (0, (J.degree j).2 - 1 + 1) := Prod.ext hj1 (by simp only; omega)
    refine ⟨i, j, (J.degree i).1 - 1, (J.degree j).2 - 1, hi, hj, ?_, ?_⟩
    · exact hgi
    · exact hgj

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
