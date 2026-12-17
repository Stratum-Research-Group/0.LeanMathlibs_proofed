import Desingularization.FunctorialResolution.JetTubes.JetSetup.LiftsOfTruncatedPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TruncatedPointsOfTransitions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CloseGroupoidPointProperty
import Desingularization.FunctorialResolution.JetTubes.JetSetup.JetDistanceBound
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TwistInvariance
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

lemma target_algebraMap {κ : Type u} [Field κ] [Algebra k κ] (ε : FrameGroupoidRing k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank →+* HahnRing κ)
    (hεk : ∀ c : k, ε (algebraMap k _ c) = algebraMap k (HahnRing κ) c) (c : k) :
    pointTarget ε (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (HahnRing κ) c := by
  show ε (targetMap k _ _ (algebraMap k _ c)) = _
  rw [← hεk c]
  congr 1
  simp only [targetMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact (IsScalarTower.algebraMap_apply k _ _ c).symm

include S in
lemma eval_sectionLift {Λ : Type u} [CommRing Λ] (F : Q.bigradedAlgebra →+* Λ) (hlev : ∀ a ∈ Q.baseIdeal ^ m, F (algebraMap A Q.bigradedAlgebra a) = 0)
    (c : powerSubalgebra k Q.baseIdeal q) : F (algebraMap A Q.bigradedAlgebra (S.jetLift c)) = F (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) := by
  have h : S.jetLift c - quotientLift (Q.baseIdeal ^ m) (S.truncatedJetMap c) ∈ Q.baseIdeal ^ m := by
    rw [← Ideal.Quotient.eq, S.jetLift_spec]
    exact (Function.surjInv_eq Ideal.Quotient.mk_surjective _).symm
  have h0 := hlev _ h
  rwa [map_sub, map_sub, sub_eq_zero] at h0

include S in
lemma levelIdeal_eval_mod {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (hT : P.HasParameter t) {j : ℕ} (hj : j ≤ m) :
    ∀ a ∈ Q.baseIdeal ^ m, ((Ideal.Quotient.mk (Ideal.span {t ^ j})).comp P.eval) (algebraMap A Q.bigradedAlgebra a) = 0 := by
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine (pow_dvd_pow t hj).trans ?_
  have hle : Ideal.map (P.eval.comp (algebraMap A Q.bigradedAlgebra)) Q.baseIdeal ≤ Ideal.span {t} := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, RingHom.comp_apply, Ideal.mem_span_singleton]
    exact S.t_dvd_of_mem_ideal _ P t hT b hb
  have hmem := Ideal.mem_map_of_mem (P.eval.comp (algebraMap A Q.bigradedAlgebra)) ha
  rw [Ideal.map_pow] at hmem
  have h2 := Ideal.pow_right_mono hle m hmem
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2

private lemma hahnNorm_pow_eq {κ : Type u} [Field κ] (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, HahnNorm.hahnNorm_one]
  | succ n ih => rw [pow_succ, HahnNorm.hahnNorm_mul, ih, pow_succ]

private lemma mem_span_pow_of_le {R : Type u} [CommRing R] {x y : R} {a b : ℕ} (hab : b ≤ a)
    (hx : x ∈ Ideal.span {y ^ a}) : x ∈ Ideal.span {y ^ b} :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow y hab) hx

private theorem max_fittingValue_eq_of_basisChange (hFP : FittingValueInvariantUnderJetBasisChange.{u}) [PerfectField k]
    {p e : ℕ} [Fact p.Prime] [CharP k p] [Algebra.FiniteType k A] (hq : q = p ^ e)
    {κ : Type u} [Field κ] [Algebra k κ] (κ' : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K) (hJ : Q.IsJetBasis q m κ' J w)
    (hpres : Q.IsPresentedInDegree J.degreeBound) (hfg : Q.bigradedAlgebra.FG) (hrad : Q.baseIdeal.IsRadical)
    (hmq : m ≤ q) (he : 1 ≤ e) (hprime : Q.baseIdeal.IsPrime) (hsm : Algebra.Smooth k (A ⧸ Q.baseIdeal))
    (hpow : ∀ x : A, κ' ⟨Ideal.Quotient.mk Q.baseIdeal x ^ q, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal q x⟩ =
      Ideal.Quotient.mk (Q.baseIdeal ^ m) (x ^ q))
    (hchart : ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂})
    (D : ℕ) (P P' : Q.FibrePoint (HahnRing κ)) (t₀ : HahnRing κ)
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c)
    (hP'k : ∀ c : k, P'.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c)
    (hPt : P.HasParameter t₀) (hP't : P'.HasParameter t₀) (h0 : 0 < hahnNorm t₀) (h1 : hahnNorm t₀ < 1)
    (hdP : ∀ a ∈ Q.baseIdeal, t₀ ∣ P.eval (algebraMap A Q.bigradedAlgebra a))
    (hdP' : ∀ a ∈ Q.baseIdeal, t₀ ∣ P'.eval (algebraMap A Q.bigradedAlgebra a))
    (m' : ℕ) (hm' : m' ≤ m) (ε : J.BasisChange (HahnRing κ ⧸ Ideal.span {t₀ ^ m'}))
    (hs : ∀ c, ε.source c = Ideal.Quotient.mk (Ideal.span {t₀ ^ m'})
      (P.eval (algebraMap A Q.bigradedAlgebra (quotientLift (Q.baseIdeal ^ m) (κ' c)))))
    (ht : ∀ c, ε.target c = Ideal.Quotient.mk (Ideal.span {t₀ ^ m'})
      (P'.eval (algebraMap A Q.bigradedAlgebra (quotientLift (Q.baseIdeal ^ m) (κ' c)))))
    (hg : ∀ l, Ideal.Quotient.mk (Ideal.span {t₀ ^ m'}) (P.eval (Q.generator (hJ.1 l))) =
      ∑ s, ε.matrix s l * Ideal.Quotient.mk (Ideal.span {t₀ ^ m'}) (P'.eval (Q.generator (hJ.1 s))))
    {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
    (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1))
    (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    (hu' : IsUnit (P'.eval (Q.generator h₁' * Q.generator h₂'))) :
    max (fittingValueAtArc k P' h₁' h₂' hu' D) (hahnNorm t₀ ^ m') =
      max (fittingValueAtArc k P h₁ h₂ hu D) (hahnNorm t₀ ^ m') := by
  subst hq
  exact hFP k p κ A K Q e m κ' J w hJ hpres hfg hrad hmq he hprime hsm hpow hchart D P P' t₀ hPk hP'k hPt hP't h0 h1
    hdP hdP' m' hm' ε hs ht hg h₁ h₂ h₁' h₂' hu hu'

theorem groupoid_transition_exists (hY4a : S.ExistsCloseGroupoidPoint) (hG : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueInvariantUnderTwist.{u}) (hE' : UniqueNearestFamilyArc.{u}) (hFP : FittingValueInvariantUnderJetBasisChange.{u})
    (hchart : ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂})
    (T6 : S.TubeCover) : S.NearbyFormalPointsTransport := by
  intro κ _ _ hκ ξ₁ ξ₂ g₀ u v t₁ tx hpos hlt hξt hξc hξx P lam hPt hPk hlo hhi hdist
  have hbnd := S.level_constants_bounds
  have hm0 : m ≠ 0 := hbnd.2.2.2.2.2
  have hMfe : S.M ≤ m - S.fittingExponent := hbnd.2.2.2.2.1
  have hMm : S.M ≤ m := by have := S.m_eq; omega
  
  have hun : hahnNorm (u : HahnRing κ) = 1 := HahnNorm.isUnit_iff_hahnNorm_eq_one.mp u.isUnit
  have hn2 : hahnNorm (S.tValue ξ₂) = hahnNorm (S.tValue ξ₁) := by
    rw [hξt, HahnNorm.hahnNorm_mul, hun, one_mul]
  have hpos2 : 0 < hahnNorm (S.tValue ξ₂) := hn2 ▸ hpos
  have hlt2 : hahnNorm (S.tValue ξ₂) < 1 := hn2 ▸ hlt
  have hne2 : S.tValue ξ₂ ≠ 0 := fun h => by rw [h, HahnNorm.hahnNorm_zero] at hpos2; exact lt_irrefl _ hpos2
  
  obtain ⟨ε, hεI, hεk, hεs, hεt, hεm⟩ := hY4a κ ξ₁ ξ₂ g₀ u v t₁ tx hpos hξt hξc hξx P lam hPk hlo hdist
  
  obtain ⟨Pg, hPgt, hPgA, hPggen, hPgfit⟩ := hG k A K Q κ P (S.tValue ξ₁) u hPt hPk
  have hPgt2 : Pg.HasParameter (S.tValue ξ₂) := by rw [hξt]; exact hPgt
  have hPgk : ∀ c : k, Pg.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c := by
    intro c; rw [hPgA]; exact hPk c
  
  have := TruncatedLifts.isLocalRing_integers (κ := κ)
  obtain ⟨β, hβs, hβt, hβm⟩ := S.exists_groupoid_point (HahnRing κ) ε hεI
  have hβsrc : ∀ c, β.source c = Pg.eval (algebraMap A Q.bigradedAlgebra (S.jetLift c)) := by
    intro c
    rw [hβs, hεs, hPgA]
    rfl
  have hMunit : IsUnit β.matrix.det := (Matrix.isUnit_iff_isUnit_det _).mp β.matrix_unitCoeff
  set g : Fin S.jetData.rank → HahnRing κ := fun l => Pg.eval (Q.generator (S.isJetOf.1 l)) with hg
  set x : Fin S.jetData.rank → HahnRing κ := Matrix.vecMul g β.matrix⁻¹ with hx
  have hgx : g = Matrix.vecMul x β.matrix := by
    rw [hx, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hMunit, Matrix.vecMul_one]
  
  have hsrc : ∀ (j : ℕ), j ≤ m → ∀ c, (β.map (Ideal.Quotient.mk (Ideal.span {S.tValue ξ₂ ^ j}))).source c =
      Ideal.Quotient.mk _ (Pg.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c)))) := by
    intro j hj c
    rw [JetPresentation.BasisChange.map_σ, RingHom.comp_apply, hβsrc]
    exact S.eval_sectionLift ((Ideal.Quotient.mk _).comp Pg.eval)
      (S.levelIdeal_eval_mod Pg (S.tValue ξ₂) hPgt2 hj) c
  
  obtain ⟨Pb, hPbLev, hPbσ, hPbgen, ⟨i, j, a', b', hi, hj, hPbu⟩, hPbfl⟩ :=
    S.exists_truncated_point_of_transition Pg (S.tValue ξ₂) hPgt2 hlt2 hm0
      (β.map (Ideal.Quotient.mk (Ideal.span {S.tValue ξ₂ ^ m}))) (hsrc m le_rfl)
  let σ' : powerSubalgebra k Q.baseIdeal q →ₐ[k] HahnRing κ :=
    { toRingHom := pointTarget ε, commutes' := S.target_algebraMap ε hεk }
  have hbase : ∀ c, Pb.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) =
      Ideal.Quotient.mk _ (σ' c) := by
    intro c
    rw [hPbσ, JetPresentation.BasisChange.map_σ₁, RingHom.comp_apply, hβt]
    rfl
  have hxb : ∀ l, Pb.eval (Q.generator (S.isJetOf.1 l)) = Ideal.Quotient.mk _ (x l) := by
    intro l
    have hv : (Ideal.Quotient.mk (Ideal.span {S.tValue ξ₂ ^ m})) ∘ g =
        Matrix.vecMul (fun s => Pb.eval (Q.generator (S.isJetOf.1 s))) (β.matrix.map (Ideal.Quotient.mk _)) := by
      funext l'
      rw [Function.comp_apply, hPbgen l', JetPresentation.BasisChange.map_g]
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [hx, RingHom.map_vecMul, hv, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hMunit,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
  
  obtain ⟨P', hP't, hP'k, hP'gen, hP'lift⟩ :=
    S.exists_lift_of_truncated_point hE' T6 hκ (S.tValue ξ₂) hne2 hlt2 σ' x Pb hPbLev hbase hxb i j a' b' hi hj hPbu
      (hPbfl j b' hj)
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, HahnNorm.hahnNorm_zero] at hlo
    exact absurd hlo (not_le.mpr (pow_pos hpos _))
  refine ⟨P', hP't, hP'k, ?_, ?_⟩
  · 
    refine S.jetDistance_le ξ₂ P' lam (S.tValue ξ₂) σ'.toRingHom x (fun c => hεt c) ?_
      (fun c => mem_span_pow_of_le hMfe (hP'lift c)) (fun s => mem_span_pow_of_le hMfe (hP'gen s)) ?_
    · intro s
      have hd : ∀ l, g l - Matrix.vecMul (S.uValues ξ₂) β.matrix l ∈ Ideal.span {lam} := by
        intro l
        have h1 := hεm l
        rw [hβm]
        convert h1 using 1
        rw [hg]
        dsimp only
        rw [hPggen]
        simp only [Matrix.vecMul, dotProduct]
        congr 1
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      have hxs : x s - S.uValues ξ₂ s =
          Matrix.vecMul (fun l => g l - Matrix.vecMul (S.uValues ξ₂) β.matrix l) β.matrix⁻¹ s := by
        show _ = Matrix.vecMul (g - Matrix.vecMul (S.uValues ξ₂) β.matrix) β.matrix⁻¹ s
        rw [Matrix.sub_vecMul, Pi.sub_apply, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hMunit, Matrix.vecMul_one]
      rw [hxs]
      simp only [Matrix.vecMul, dotProduct]
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hd l)
    · rw [Ideal.mem_span_singleton, HahnNorm.dvd_iff_hahnNorm_le hlam0, hahnNorm_pow_eq, hn2]
      exact hlo
  · 
    intro D n₁ n₁' n₂ n₂' a₁ a₂ b₁ b₂ h₁ h₂ h₁' h₂' hu hu'
    have huPg : IsUnit (Pg.eval (Q.generator h₁ * Q.generator h₂)) := by
      rw [map_mul, hPggen, hPggen, mul_mul_mul_comm, ← map_mul]
      exact ((u⁻¹.isUnit.pow _).mul (u⁻¹.isUnit.pow _)).mul hu
    have he1 : 1 ≤ S.e := by
      by_contra he0
      have h1 := S.m_le_q
      rw [S.q_eq, show S.e = 0 by omega, pow_zero] at h1
      have := S.m_eq
      omega
    have := S.perfectField
    have := S.p_prime
    have := S.charP
    have := S.finiteType
    have htgt : ∀ c, (β.map (Ideal.Quotient.mk (Ideal.span {S.tValue ξ₂ ^ S.M}))).target c =
        Ideal.Quotient.mk _ (P'.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c)))) := by
      intro c
      rw [JetPresentation.BasisChange.map_σ₁, RingHom.comp_apply, hβt]
      have h1 : Ideal.Quotient.mk (Ideal.span {S.tValue ξ₂ ^ S.M}) (P'.eval (algebraMap A Q.bigradedAlgebra (S.jetLift c))) =
          Ideal.Quotient.mk _ (σ' c) := Ideal.Quotient.eq.mpr (mem_span_pow_of_le hMfe (hP'lift c))
      have h2 := S.eval_sectionLift ((Ideal.Quotient.mk (Ideal.span {S.tValue ξ₂ ^ S.M})).comp P'.eval)
        (S.levelIdeal_eval_mod P' (S.tValue ξ₂) hP't hMm) c
      simp only [RingHom.comp_apply] at h2
      rw [← h2]
      exact h1.symm
    have hmat : ∀ l, Ideal.Quotient.mk (Ideal.span {S.tValue ξ₂ ^ S.M}) (Pg.eval (Q.generator (S.isJetOf.1 l))) =
        ∑ s, (β.map (Ideal.Quotient.mk (Ideal.span {S.tValue ξ₂ ^ S.M}))).matrix s l *
          Ideal.Quotient.mk _ (P'.eval (Q.generator (S.isJetOf.1 s))) := by
      intro l
      have h1 : Pg.eval (Q.generator (S.isJetOf.1 l)) = ∑ s, β.matrix s l * x s := by
        change g l = _
        rw [hgx]
        simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [h1, map_sum, JetPresentation.BasisChange.map_g]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Matrix.map_apply, Ideal.Quotient.eq.mpr (mem_span_pow_of_le hMfe (hP'gen s))]
    have key := max_fittingValue_eq_of_basisChange hFP S.q_eq S.truncatedJetMap S.jetData S.jetElements S.isJetOf
      S.presented S.reesAlgebra_fg S.ideal_isRadical S.m_le_q he1 S.ideal_isPrime S.smooth_quotient S.truncatedJetMap_pow
      hchart D Pg P' (S.tValue ξ₂) hPgk hP'k hPgt2 hP't hpos2 hlt2 (S.t_dvd_of_mem_ideal _ Pg _ hPgt2)
      (S.t_dvd_of_mem_ideal _ P' _ hP't) S.M hMm _ (hsrc S.M hMm) htgt hmat h₁ h₂ h₁' h₂' huPg hu'
    rw [hn2] at key
    rw [key, hPgfit D h₁ h₂ hu huPg]

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
