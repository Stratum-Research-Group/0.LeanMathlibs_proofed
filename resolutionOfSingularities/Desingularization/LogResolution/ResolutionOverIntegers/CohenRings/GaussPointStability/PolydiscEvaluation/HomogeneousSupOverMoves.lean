import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentSum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.TwistFactor
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.UnitTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TwistedEvaluation (apply_eq_mul_twistFactor_of_mem_piece twistFactor twistFactor_ne_zero twistFactor_add)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {tt : Fin m → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' tt}

theorem eval_congr (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' tt) {x y : K'} (h : x = y) (hx : x ∈ X.R) (hy : y ∈ X.R) :
    X.η ⟨x, hx⟩ = X.η ⟨y, hy⟩ := by subst h; rfl

theorem eval_homogeneous_of_twist_by_oneUnits (S : PolydiscData V F₀ N X' P) (hRL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v)
    {Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' tt} [IsDomain (UntiltRing V Q.ξ)] {q : PolydiscPoint p O S.c.n l} (hq : IsOpenUnitBallPoint V q.1 q.2.1)
    (hQ : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q) (γ : Fin l → Oˣ)
    (d' : IsDistinguished V Q.ξ) (R' : Subalgebra k K') (η' : R' →+* UntiltField V Q.ξ) (k' : ∀ x : R', η' x = 0 ↔ ¬ IsUnitIn R' (x : K'))
    (a' : ∀ i, untiltFieldNorm V Q.ξ (η' (algebraMap k R' (tt i))) < 1) (b' : ∀ c : k, untiltFieldNorm V Q.ξ (η' (algebraMap k R' c)) ≤ 1)
    (hQ' : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v (⟨Q.ξ, d', R', η', k', a', b'⟩ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' tt) (q.1, q.2.1, fun i => q.2.2 i * γ i))
    {f : K'} {d : Fin l → ℤ} (hfd : f ∈ X'.F.G.pc d) {a b : K'} (ha : a ∈ S.chartRing) (hb : b ∈ S.chartRing)
    (hfab : f * b = a) (hbη : ∀ h : b ∈ Q.R, Q.η ⟨b, h⟩ ≠ 0) (hfQ : f ∈ Q.R) :
    ∃ hf' : f ∈ R', η' ⟨f, hf'⟩ = Q.η ⟨f, hfQ⟩ *
      twistFactor (fun i => algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (γ i)))) d := by
  set Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' tt := ⟨Q.ξ, d', R', η', k', a', b'⟩ with hQ'def
  obtain ⟨hleQ, -⟩ := exists_laurentSubalgebra_le_support_isEvalAt S hq hQ
  obtain ⟨hleQ', -⟩ := exists_laurentSubalgebra_le_support_isEvalAt (Z := Q') (q := (q.1, q.2.1, fun i => q.2.2 i * γ i)) S hq hQ'
  have hgl : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v = laurentSubalgebra (k := k) S.c X'.v := (LaurentSubalgebra.laurentSubalgebra_eq S.c X'.v).symm
  let e : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v →+* UntiltField V Q.ξ :=
    Q.η.comp (Subalgebra.inclusion (hgl.le.trans hleQ)).toRingHom
  let e' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v →+* UntiltField V Q.ξ :=
    η'.comp (Subalgebra.inclusion (hgl.le.trans hleQ')).toRingHom
  set t : Fin l → UntiltField V Q.ξ :=
    fun i => algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (γ i))) with htdef
  have ht : ∀ i, t i ≠ 0 := fun i =>
    LaurentSubalgebra.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V Q.dist (by rw [(ChartDistanceProperties.untiltNormIsValuation V Q.ξ Q.dist).1]; exact LaurentSubalgebra.v_coe_unit_ne_zero V (γ i))
  have hιC : ∀ y : S.c.A, ((Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v (MvPolynomial.C y) : _) : K') =
      algebraMap K K' (y : K) := fun y => by rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.coe_evalToLaurentSubalgebra, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField_C]
  have hιX : ∀ i, ((Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v (MvPolynomial.X i) : _) : K') = X'.v i :=
    fun i => by rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.coe_evalToLaurentSubalgebra, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField_X]
  have hA : ∀ y : S.c.A, e' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra _ _ _ (MvPolynomial.C y)) = e (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra _ _ _ (MvPolynomial.C y)) := by
    intro y
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (S.c.fch.ι y)
    obtain ⟨h1, e1⟩ := hQ.2.1 y s hs
    obtain ⟨h2, e2⟩ := hQ'.2.1 y s hs
    change η' ⟨_, _⟩ = Q.η ⟨_, _⟩
    rw [eval_congr Q' (hιC _) _ h2, eval_congr Q (hιC _) _ h1]
    exact e2.trans e1.symm
  have hvt : ∀ i, e' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra _ _ _ (MvPolynomial.X i)) = e (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra _ _ _ (MvPolynomial.X i)) * t i := by
    intro i
    obtain ⟨h1, e1⟩ := hQ.2.2 i
    obtain ⟨h2, e2⟩ := hQ'.2.2 i
    change η' ⟨_, _⟩ = Q.η ⟨_, _⟩ * t i
    rw [eval_congr Q' (hιX _) _ h2, eval_congr Q (hιX _) _ h1]
    change η' ⟨X'.v i, h2⟩ = _ at e2 ⊢
    rw [e2, e1, htdef]
    dsimp only
    rw [Units.val_mul, ← mul_assoc, map_mul, map_mul, map_mul]
  have hπ : e (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra _ _ _ (MvPolynomial.C (boundaryMonomial S.c))) ≠ 0 := by
    obtain ⟨h1, e1⟩ := hQ.2.1 (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    change Q.η ⟨_, _⟩ ≠ 0
    rw [eval_congr Q (hιC _) _ h1]
    rw [show (⟨algebraMap K K' ((boundaryMonomial S.c : S.c.A) : K), h1⟩ : Q.R) = ⟨toExtensionField S.c (boundaryMonomial S.c), h1⟩ from rfl, e1]
    exact LaurentSubalgebra.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V Q.dist (LaurentSubalgebra.untiltNorm_eval_monomial_ne_zero V S.c.C S.j S.τ S.J S.lift.2.1 S.isFormalExpansionMap q.1 q.2.1 hq Q.dist)
  have hv0 : ∀ i, e (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra _ _ _ (MvPolynomial.X i)) ≠ 0 := by
    intro i
    obtain ⟨h1, e1⟩ := hQ.2.2 i
    change Q.η ⟨_, _⟩ ≠ 0
    rw [eval_congr Q (hιX _) _ h1, e1]
    have hb0 : S.vb i ≠ 0 := by
      intro h0; apply S.vne i; rw [seminorm_eq_of_isTiltAt P (S.tilt i), h0, map_zero, NNReal.coe_zero]
    exact LaurentSubalgebra.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V Q.dist (LaurentSubalgebra.untiltNorm_teichmuller_mul_unit_ne_zero V Q.dist hb0 (q.2.2 i))
  have hRaQ : S.chartRing ≤ Q.R := hRL.trans hleQ
  obtain ⟨l₀, a', b', ha'A, ha'd, hb'A, hb'd, ⟨hb'Q, hb'η⟩, hfab'⟩ :=
    exists_homogeneous_fraction X'.F.G S.inv Q hRaQ hfd ha hb (hbη _) hfab
  have tw_a := apply_eq_mul_twistFactor_of_mem_piece S.c.A (boundaryMonomial S.c) X'.v X'.indep X'.F.G X'.deg0 X'.degv e e' t ht hA hvt hπ hv0
    ⟨a', hgl.symm.le (hRL ha'A)⟩ _ ha'd
  have tw_b := apply_eq_mul_twistFactor_of_mem_piece S.c.A (boundaryMonomial S.c) X'.v X'.indep X'.F.G X'.deg0 X'.degv e e' t ht hA hvt hπ hv0
    ⟨b', hgl.symm.le (hRL hb'A)⟩ _ hb'd
  change η' ⟨a', _⟩ = Q.η ⟨a', _⟩ * _ at tw_a
  change η' ⟨b', _⟩ = Q.η ⟨b', _⟩ * _ at tw_b
  have hb'η' : η' ⟨b', hleQ' (hRL hb'A)⟩ ≠ 0 := by
    rw [tw_b]; exact mul_ne_zero (by rwa [eval_congr Q rfl _ hb'Q]) (twistFactor_ne_zero ht _)
  have hU := isUnitIn_of_eval_ne_zero Q' _ hb'η'
  have hf' : f ∈ R' := by
    have : f = a' * b'⁻¹ := by rw [← hfab', mul_inv_cancel_right₀ hU.2.1]
    rw [this]; exact mul_mem (hleQ' (hRL ha'A)) hU.2.2
  refine ⟨hf', mul_right_cancel₀ hb'η' ?_⟩
  have e1 : η' ⟨f, hf'⟩ * η' ⟨b', hleQ' (hRL hb'A)⟩ = η' ⟨a', hleQ' (hRL ha'A)⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext hfab'
  have e2 : Q.η ⟨f, hfQ⟩ * Q.η ⟨b', hleQ (hRL hb'A)⟩ = Q.η ⟨a', hleQ (hRL ha'A)⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext hfab'
  rw [e1, tw_a, tw_b, ← e2, twistFactor_add ht]; ring
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def classInUntiltField (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : WittVector p O →+* UntiltField V ξ :=
  (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp (Ideal.Quotient.mk _)

theorem untiltClass_apply (V : PerfectCompleteValuation p O) (ξ x : WittVector p O) :
    classInUntiltField V ξ x = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x) := rfl

theorem sum_single_eval_teichmuller_pow {l : ℕ} (s : Finset (Fin l → ℤ)) (z : (Fin l → ℤ) → WittVector p O) (γ : Fin l → Oˣ) :
    laurentSum (∑ d ∈ s, Finsupp.single (Finsupp.equivFunOnFinite.symm d) (z d)) γ =
      ∑ d ∈ s, z d * ((∏ i, (Units.map (WittVector.teichmuller p) (γ i)) ^ (d i) : (WittVector p O)ˣ) :
        WittVector p O) := by
  unfold laurentSum
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finsupp.sum_single_index (zero_mul _)]
  simp

theorem sum_single_equivFunOnFinite_apply {l : ℕ} (s : Finset (Fin l → ℤ)) (z : (Fin l → ℤ) → WittVector p O) {d₀ : Fin l → ℤ}
    (hd₀ : d₀ ∈ s) : (∑ d ∈ s, Finsupp.single (Finsupp.equivFunOnFinite.symm d) (z d))
      (Finsupp.equivFunOnFinite.symm d₀) = z d₀ := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single d₀]
  · simp
  · intro b _ hb; rw [Finsupp.single_apply, if_neg]; exact fun h => hb (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h; exact absurd hd₀ h

theorem untiltFieldNorm_coeff_le_of_twisted_sum_le (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)] {l : ℕ}
    (s : Finset (Fin l → ℤ)) (y : (Fin l → ℤ) → UntiltField V ξ) {d₀ : Fin l → ℤ} (hd₀ : d₀ ∈ s) (B : ℝ) (hB0 : 0 ≤ B)
    (h : ∀ γ : Fin l → Oˣ, (∀ i, V.v ((γ i : O) - 1) < 1) → ((untiltFieldNorm V ξ (∑ d ∈ s, y d *
      twistFactor (fun i => algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (γ i)))) d) :
        NNReal) : ℝ) ≤ B) :
    ((untiltFieldNorm V ξ (y d₀) : NNReal) : ℝ) ≤ B := by
  classical
  have hcy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V ξ hξ
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (UntiltRing V ξ)) (s.image y)
  have hz : ∀ d ∈ s, ∃ z : WittVector p O, b • y d = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ z) := by
    intro d hd
    obtain ⟨z', hz'⟩ := hint (y d) (Finset.mem_image_of_mem y hd)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
    exact ⟨z, hz'.symm⟩
  choose! z hz using hz
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hw0 : classInUntiltField V ξ w ≠ 0 := by
    rw [untiltClass_apply]; exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors (UntiltField V ξ) le_rfl hb
  have hnc : ∀ x, untiltFieldNorm V ξ (classInUntiltField V ξ x) = untiltNorm V ξ x := fun x => by
    rw [untiltClass_apply, hcy.2.2.2.2.2.1, hcy.1]
  have hyz : ∀ d ∈ s, y d * classInUntiltField V ξ w = classInUntiltField V ξ (z d) := by
    intro d hd; rw [untiltClass_apply, untiltClass_apply, ← hz d hd, Algebra.smul_def]; exact mul_comm _ _
  have hnw : 0 < untiltNorm V ξ w := by
    rw [← hnc]; exact pos_iff_ne_zero.2 fun h0 => hw0 ((hcy.2.2.2.2.1 _).1 h0)
  set F := ∑ d ∈ s, Finsupp.single (Finsupp.equivFunOnFinite.symm d) (z d)
  have hB' : ∀ γ : Fin l → Oˣ, (∀ i, V.v ((γ i : O) - 1) < 1) →
      untiltNorm V ξ (laurentSum F γ) ≤ (⟨B * untiltNorm V ξ w, mul_nonneg hB0 (untiltNorm V ξ w).2⟩ : NNReal) := by
    intro γ hγ
    set t : Fin l → UntiltField V ξ :=
      fun i => algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (γ i)))
    have hu : ∀ d : Fin l → ℤ, classInUntiltField V ξ (((∏ i, (Units.map (WittVector.teichmuller p) (γ i)) ^ (d i) :
        (WittVector p O)ˣ)) : WittVector p O) = twistFactor t d := by
      intro d
      have hm := Units.coe_map (classInUntiltField V ξ).toMonoidHom (∏ i, (Units.map (WittVector.teichmuller p) (γ i)) ^ (d i))
      refine hm.symm.trans ?_
      simp only [map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.coe_map, twistFactor, t]
      rfl
    have e : classInUntiltField V ξ (laurentSum F γ) = (∑ d ∈ s, y d * twistFactor t d) * classInUntiltField V ξ w := by
      rw [sum_single_eval_teichmuller_pow, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [map_mul, hu, ← hyz d hd]; ring
    have h1 := h γ hγ
    rw [← hnc, e, hcy.2.2.1, hnc]
    show ((untiltFieldNorm V ξ (∑ d ∈ s, y d * twistFactor t d)) : ℝ) * (untiltNorm V ξ w : ℝ) ≤ B * untiltNorm V ξ w
    exact mul_le_mul_of_nonneg_right h1 (untiltNorm V ξ w).2
  have hc := untiltNorm_coeff_le_of_untiltNorm_laurentSum_le V hξ F (Finsupp.equivFunOnFinite.symm d₀) _ hB'
  rw [sum_single_equivFunOnFinite_apply s z hd₀, ← hnc, ← hyz d₀ hd₀, hcy.2.2.1, hnc] at hc
  have hc' : ((untiltFieldNorm V ξ (y d₀) : NNReal) : ℝ) * untiltNorm V ξ w ≤ B * untiltNorm V ξ w := by exact_mod_cast hc
  exact le_of_mul_le_mul_right hc' (by exact_mod_cast hnw)
end

theorem summand_le_sup_over_moves_of_homogeneous {k : Type u} [CommRing k] [IsLocalRing k] (hS : TubePointsHaveSetup k) (hEv : ExistsEvalAtPolydiscPoint k) (hR : ChartRingLeLaurentSubalgebra k) (hOpenMovesArePolydiscPoints : OpenMovesArePolydiscPoints k)
    (hP : PolydiscPointIsClosedMove k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSupIndependence.SupOpenMovesHomogeneousSummandLe k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb _hbig P hP' R hRX hcen s f hf d₀ hd₀
  classical
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hFrobeniusLiftBase
  have hPtF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hFrobeniusLiftBase
  obtain ⟨S⟩ := hS K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP'
  have hRL := hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP' S
  obtain ⟨E, hE⟩ := existsLaurentRepresentation hEv hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP' S
  obtain ⟨qP, hqPb, -, hqPγ, hqPL⟩ :=
    hOpenMovesArePolydiscPoints K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP' S P (move_self hBase hPtF hCy hP' S true)
  obtain ⟨𝔭, h𝔭, hR𝔭⟩ := S.cen P (move_self hBase hPtF hCy hP' S false) R hRX hcen
  have hrep : ∀ x ∈ R, ∃ a ∈ S.chartRing, ∃ b ∈ S.chartRing, P.seminorm b = 1 ∧ x * b = a := by
    intro x hx
    rw [hR𝔭] at hx
    obtain ⟨a, b, hb𝔭, rfl⟩ := (AdjoinInverseChart.mem_localizationAt_iff h𝔭).1 hx
    have hb0 : (b : K') ≠ 0 := fun h0 => hb𝔭 (by rw [show b = 0 from Subtype.ext h0]; exact zero_mem _)
    have hbR : (b : K') ∈ R := by rw [hR𝔭]; exact AdjoinInverseChart.le_localizationAt _ _ b.2
    have hU : IsUnitIn R b := ⟨hbR, hb0, by rw [hR𝔭]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb𝔭, rfl⟩)⟩
    have h1 := hcen.2 b hbR
    exact ⟨a, a.2, b, b.2, le_antisymm h1.1 (not_lt.1 fun hlt => (h1.2.1 hlt) hU), div_mul_cancel₀ _ hb0⟩
  have hval : ∀ (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (q : PolydiscPoint p O S.c.n l), IsOpenUnitBallPoint V q.1 q.2.1 →
      (∀ i, V.v ((q.2.2 i : O) - 1) < 1) → IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q → ∀ x ∈ R,
      ∃ hx : x ∈ Q.R, Q.seminorm x ≤ 1 ∧ ∃ a ∈ S.chartRing, ∃ b ∈ S.chartRing, (∀ h : b ∈ Q.R, Q.η ⟨b, h⟩ ≠ 0) ∧ x * b = a := by
    intro Q q hq hγ hQL x hx
    obtain ⟨a, ha, b, hb, hPb, hxab⟩ := hrep x hx
    have hQb : Q.seminorm b = 1 := seminorm_eq_one_of_seminorm_eq_one_of_isPolydiscPointOf S hE hRL hqPb hqPγ hqPL hq hγ hQL hb hPb
    obtain ⟨hle, -⟩ := exists_laurentSubalgebra_le_support_isEvalAt S hq hQL
    have hbQ : b ∈ Q.R := hle (hRL hb)
    have hbη : ∀ h : b ∈ Q.R, Q.η ⟨b, h⟩ ≠ 0 := fun h => eval_ne_zero_of_seminorm_ne_zero Q h (by rw [hQb]; exact one_ne_zero)
    have hU := isUnitIn_of_eval_ne_zero Q hbQ (hbη hbQ)
    have hxQ : x ∈ Q.R := by
      have : x = a * b⁻¹ := by rw [← hxab, mul_inv_cancel_right₀ hU.2.1]
      rw [this]; exact mul_mem (hle (hRL ha)) hU.2.2
    refine ⟨hxQ, ?_, a, ha, b, hb, hbη, hxab⟩
    have hm := ChartLiftSeminorm.seminorm_mul hCy Q hxQ hbQ
    rw [hxab, hQb, mul_one] at hm
    rw [← hm]; exact seminorm_le_one_of_mem_chartRing S hE hRL hq hQL ha
  have hopen := fun Q (hQ : IsMove (some N) X' P Q true) => hOpenMovesArePolydiscPoints K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP' S Q hQ
  have hgR : (∑ d' ∈ s, f d') ∈ R := Subalgebra.sum_mem _ fun d hd => (hf d hd).1
  unfold GaussPoint.supOpenMoves
  have hbdd : BddAbove {t | ∃ Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀, IsMove (some N) X' P Q true ∧ t = Q.seminorm (∑ d' ∈ s, f d')} := by
    refine ⟨1, ?_⟩
    rintro t ⟨Q, hQ, rfl⟩
    obtain ⟨q, hq, -, hγ, hQL⟩ := hopen Q hQ
    exact (hval Q q hq hγ hQL _ hgR).2.1
  have hT0 : 0 ≤ sSup {t | ∃ Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀, IsMove (some N) X' P Q true ∧ t = Q.seminorm (∑ d' ∈ s, f d')} :=
    Real.sSup_nonneg (by rintro t ⟨Q, -, rfl⟩; exact ChartLiftSeminorm.seminorm_nonneg Q _)
  refine Real.sSup_le ?_ hT0
  rintro t ⟨Q, hQ, rfl⟩
  obtain ⟨q, hq, hqr, hγq, hQL⟩ := hopen Q hQ
  haveI := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V Q.ξ Q.dist).2.1
  let y : (Fin l → ℤ) → UntiltField V Q.ξ := fun d => if h : f d ∈ Q.R then Q.η ⟨f d, h⟩ else 0
  have hfQ : ∀ d ∈ s, f d ∈ Q.R := fun d hd => (hval Q q hq hγq hQL _ (hf d hd).1).1
  have hy : ∀ d (hd : d ∈ s), y d = Q.η ⟨f d, hfQ d hd⟩ := fun d hd => dif_pos (hfQ d hd)
  rw [ChartLiftSeminorm.seminorm_def Q (hfQ d₀ hd₀), ← hy d₀ hd₀]
  refine untiltFieldNorm_coeff_le_of_twisted_sum_le V Q.dist s y hd₀ _ hT0 fun γ hγ => ?_
  set q' : PolydiscPoint p O S.c.n l := (q.1, q.2.1, fun i => q.2.2 i * γ i) with hq'
  have hmem : q'.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {Q.ξ} := by
    rw [← hQL.1]; exact Ideal.subset_span (Set.mem_singleton _)
  have hγ' : ∀ i, V.v ((q'.2.2 i : O) - 1) < 1 := fun i => (principalUnits V).mul_mem (hγq i) (hγ i)
  obtain ⟨e'', he''⟩ := hEv K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP' S q' hq Q.ξ Q.dist hmem
  obtain ⟨Q', hξ', -, hL', -, -, -, hopen'⟩ :=
    hP K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP' S q' ⟨hq, hqr.le⟩ Q.ξ Q.dist hQL.1 e'' he''
  have hmv := hopen' hqr hγ'
  rcases Q' with ⟨ξ', d', R', η', k', a', b'⟩
  dsimp only at hξ'
  subst hξ'
  have htw : ∀ d ∈ s, ∃ hf' : f d ∈ R', η' ⟨f d, hf'⟩ = y d *
      twistFactor (fun i => algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (γ i)))) d := by
    intro d hd
    obtain ⟨-, -, a, ha, b, hb, hbη, hxab⟩ := hval Q q hq hγq hQL _ (hf d hd).1
    obtain ⟨hf', e⟩ := eval_homogeneous_of_twist_by_oneUnits S hRL hq hQL γ d' R' η' k' a' b' hL' (hf d hd).2 ha hb hxab hbη (hfQ d hd)
    exact ⟨hf', by rw [e, hy d hd]⟩
  have hgR' : (∑ d' ∈ s, f d') ∈ R' := Subalgebra.sum_mem _ fun d hd => (htw d hd).1
  refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨_, hmv, rfl⟩)
  rw [ChartLiftSeminorm.seminorm_def _ hgR']
  show _ = ((untiltFieldNorm V Q.ξ (η' ⟨_, hgR'⟩) : NNReal) : ℝ)
  have e : (⟨∑ d' ∈ s, f d', hgR'⟩ : R') = ∑ x ∈ s.attach, ⟨f x, (htw x x.2).1⟩ := by
    apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_attach s f]
  rw [e, map_sum]
  congr 2
  rw [← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun x _ => ((htw x x.2).2).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.UnitTwist
