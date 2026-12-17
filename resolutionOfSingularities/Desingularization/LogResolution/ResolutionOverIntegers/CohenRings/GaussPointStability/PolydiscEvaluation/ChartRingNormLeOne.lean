import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.CoordinateNorms
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation (castExponents castExponents_apply castExponents_injective inv_mul_sq)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k} {P : UntiltPoint V k K' t}

theorem untiltNorm_zero (ξ : WittVector p O) : untiltNorm V ξ 0 = 0 := by
  apply le_antisymm _ (by simp)
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨0, by simp, by simp⟩

theorem isMove_self (S : PolydiscData V F₀ N X' P) (hP : P ∈ untiltTube X'.F X'.F.X) : IsMove (some N) X' P P false := by
  refine ⟨hP, hP, ?_, fun i => ⟨S.vb i, 1, S.tilt i, by simpa using S.tilt i, by simp⟩⟩
  dsimp only
  refine ⟨S.c, S.j, S.j, S.τ, S.τ, S.lift, S.lift, ⟨S.tiltUniformizer, v_tiltUniformizer_lt_one S, fun s => by simp⟩, ?_⟩
  simp only [Bool.false_eq_true, if_false]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  exact Finset.sup_le fun i _ => by simp [untiltNorm_zero]

theorem seminorm_le_one_of_mem_chartRing (S : PolydiscData V F₀ N X' P) (hP : P ∈ untiltTube X'.F X'.F.X) : ∀ f ∈ S.chartRing, P.seminorm f ≤ 1 := by
  have hm := isMove_self S hP
  obtain ⟨-, -, ⟨R, hR, hcen⟩, -⟩ := hP
  obtain ⟨pr, -, rfl⟩ := S.cen P hm R hR hcen
  intro f hf
  exact (hcen.2 f (Algebra.subset_adjoin (Or.inl hf))).1

theorem adjoin_le_chartRing (S : PolydiscData V F₀ N X' P) :
    Algebra.adjoin k (((mapToExtensionField (K' := K') S.c.A : Subalgebra k K') : Set K') ∪ (S.E : Set K')) ≤ S.chartRing :=
  fun x hx => Algebra.subset_adjoin (show IsIntegral _ x from isIntegral_algebraMap (x := (⟨x, hx⟩ :
    Algebra.adjoin k (((mapToExtensionField (K' := K') S.c.A : Subalgebra k K') : Set K') ∪ (S.E : Set K')))))

theorem untiltFieldNorm_monomials_le_one (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (hP : P ∈ untiltTube X'.F X'.F.X)
    {q : PolydiscPoint p O S.c.n l} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ}
    (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e) (χ : K') (hmem : χ ∈ S.E) (hχ : χ ∈ laurentSubalgebra (k := k) S.c X'.v) :
    untiltFieldNorm V ξ (e ⟨χ, hχ⟩) ≤ 1 := by
  have hRa : χ ∈ S.chartRing := adjoin_le_chartRing S (Algebra.subset_adjoin (Or.inr hmem))
  have hcen := seminorm_le_one_of_mem_chartRing S hP χ hRa
  obtain ⟨a, b, ha, hχeq⟩ := S.mono χ hmem
  subst hχeq
  obtain ⟨h1, h1'⟩ := exists_untiltFieldNorm_laurentMonomial_eq hC hN hξ e S.c.C.xs (fun i => toExtensionField (K' := K') S.c (S.c.xA i)) X'.v
    (fun i _ => toExtensionField_mem_laurentSubalgebra S.c X'.v _) (fun i hi => inv_coordinate_mem_laurentSubalgebra hC hN S i hi) (var_mem_laurentSubalgebra S.c X'.v) (inv_var_mem_laurentSubalgebra S.c X'.v)
    (fun i => V.v (S.τ i)) (fun j => V.v (S.vb j)) (fun i hi => untiltFieldNorm_coordinate_of_isEvalAt hC hN S hξ he i hi) (untiltFieldNorm_var_of_isEvalAt hC hN S hξ he)
    (v_coordinateTilt_ne_zero S) (v_varTilt_ne_zero hC hN S) a b ha
  obtain ⟨h2, h2'⟩ := exists_untiltFieldNorm_laurentMonomial_eq hC hN P.dist (P.η : P.R →+* UntiltField V P.ξ) S.c.C.xs
    (fun i => toExtensionField (K' := K') S.c (S.c.xA i)) X'.v
    (fun i hi => (exists_untiltFieldNorm_eval_coordinate hC hN S i hi).1)
    (fun i hi => inv_mem_support_of_untiltFieldNorm_ne_zero hC (exists_untiltFieldNorm_eval_coordinate hC hN S i hi).1 (by rw [(exists_untiltFieldNorm_eval_coordinate hC hN S i hi).2]; exact v_coordinateTilt_ne_zero S i hi))
    (fun j => (exists_untiltFieldNorm_eval_var hC hN S j).1)
    (fun j => inv_mem_support_of_untiltFieldNorm_ne_zero hC (exists_untiltFieldNorm_eval_var hC hN S j).1 (by rw [(exists_untiltFieldNorm_eval_var hC hN S j).2]; exact v_varTilt_ne_zero hC hN S j))
    (fun i => V.v (S.τ i)) (fun j => V.v (S.vb j)) (fun i hi => (exists_untiltFieldNorm_eval_coordinate hC hN S i hi).2) (fun j => (exists_untiltFieldNorm_eval_var hC hN S j).2)
    (v_coordinateTilt_ne_zero S) (v_varTilt_ne_zero hC hN S) a b ha
  have hP1 : untiltFieldNorm V P.ξ (P.η ⟨_, h2⟩) ≤ 1 := by
    have hcen' : P.seminorm ((∏ i, toExtensionField (K' := K') S.c (S.c.xA i) ^ a i) * ∏ j, X'.v j ^ b j) ≤ 1 := hcen
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm at hcen'
    rw [dif_pos h2] at hcen'
    exact_mod_cast hcen'
  calc untiltFieldNorm V ξ (e ⟨_, hχ⟩) = _ := h1'
    _ = untiltFieldNorm V P.ξ (P.η ⟨_, h2⟩) := h2'.symm
    _ ≤ 1 := hP1

theorem untiltFieldNorm_chartRing_le_one (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (hP : P ∈ untiltTube X'.F X'.F.X)
    (hR : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v)
    {q : PolydiscPoint p O S.c.n l} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ}
    (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e) : ∀ a (ha : a ∈ S.chartRing), untiltFieldNorm V ξ (e ⟨a, hR ha⟩) ≤ 1 := by
  have hTL := (adjoin_le_chartRing S).trans hR
  have hk : ∀ r : k, untiltFieldNorm V ξ (e (algebraMap k (laurentSubalgebra (k := k) S.c X'.v) r)) ≤ 1 := by
    intro r
    obtain ⟨s, hs⟩ := exists_toExtensionField_eq_algebraMap (K' := K') S.c r
    have : algebraMap k (laurentSubalgebra (k := k) S.c X'.v) r = ⟨toExtensionField S.c s, toExtensionField_mem_laurentSubalgebra S.c X'.v s⟩ := Subtype.ext hs.symm
    rw [this, he.1 _ (liftFromChartRing S.c s) (mk_liftFromChartRing S.c s) (toExtensionField_mem_laurentSubalgebra S.c X'.v s), untiltFieldNorm_algebraMap_mk hC hξ]
    exact (hN ξ hξ).2.2.2.2.2.1 _
  have hgen : ∀ x ∈ (((mapToExtensionField (K' := K') S.c.A : Subalgebra k K') : Set K') ∪ (S.E : Set K')),
      ∀ hx : x ∈ laurentSubalgebra (k := k) S.c X'.v, untiltFieldNorm V ξ (e ⟨x, hx⟩) ≤ 1 := by
    rintro x (hx | hx) hxL
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hx
      have : (⟨_, hxL⟩ : laurentSubalgebra (k := k) S.c X'.v) = ⟨toExtensionField S.c ⟨a, ha⟩, toExtensionField_mem_laurentSubalgebra S.c X'.v ⟨a, ha⟩⟩ :=
        Subtype.ext (by simp [toExtensionField])
      rw [this, he.1 _ (liftFromChartRing S.c ⟨a, ha⟩) (mk_liftFromChartRing S.c _) (toExtensionField_mem_laurentSubalgebra S.c X'.v _), untiltFieldNorm_algebraMap_mk hC hξ]
      exact (hN ξ hξ).2.2.2.2.2.1 _
    · exact untiltFieldNorm_monomials_le_one hC hN S hP hξ he x hx hxL
  have hTb := norm_le_one_of_mem_adjoin hC hξ e _ hTL hk hgen
  have hint : ∀ x ∈ {x : K' | IsIntegral (Algebra.adjoin k (((mapToExtensionField (K' := K') S.c.A : Subalgebra k K') : Set K') ∪
      (S.E : Set K'))) x}, ∀ hx : x ∈ laurentSubalgebra (k := k) S.c X'.v, untiltFieldNorm V ξ (e ⟨x, hx⟩) ≤ 1 :=
    fun x hx hxL => norm_le_one_of_isIntegral hC hN hξ hTL e hTb x hxL hx
  exact norm_le_one_of_mem_adjoin hC hξ e _ hR hk hint
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
