import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PointOfRingHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ClosedMoveIsPolydiscPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.WittResidue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ZariskiChartLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_lt_one_of_sub_mem_span (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ')
    {x y : WittVector p O} (hx : untiltNorm V ξ x < 1) {ϖ : O} (hϖ : V.v ϖ < 1)
    (hxy : Ideal.Quotient.mk (Ideal.span {ξ'}) y - Ideal.Quotient.mk _ x ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p ϖ)}) : untiltNorm V ξ' y < 1 := by
  have hN' := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ' hξ'
  have hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue V x = 0 := by
    by_contra h
    rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.untiltNorm_eq_one_iff V hξ x).2 h] at hx
    exact lt_irrefl _ hx
  have hx' : untiltNorm V ξ' x < 1 :=
    lt_of_le_of_ne (hN'.2.2.2.2.2.1 x) (fun h => ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.untiltNorm_eq_one_iff V hξ' x).1 h) hr)
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 hxy
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have hd : y - x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ'} : Set (WittVector p O)) := by
    have h1 : y - x - c * WittVector.teichmuller p ϖ ∈ Ideal.span {ξ'} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul, hc', sub_self]
    have h2 : y - x = c * WittVector.teichmuller p ϖ + (y - x - c * WittVector.teichmuller p ϖ) := by ring
    rw [h2]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))) ?_
    exact (Ideal.span_mono (Set.subset_insert _ _) : Ideal.span {ξ'} ≤ _) h1
  have hdv : untiltNorm V ξ' (y - x) < 1 := lt_of_le_of_lt ((hN'.2.2.2.1 (y - x) ϖ).2 hd) hϖ
  have e : y = x + (y - x) := by ring
  rw [e]
  exact lt_of_le_of_lt (hN'.2.2.1 _ _) (max_lt hx' hdv)
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem exists_ringHom_subalgebra_untiltField {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (j : c.S →+* WittVector p O) :
    ∃ f : c.A →+* UntiltField V (j (c.C.definingEquation p)), ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      f a = algebraMap (UntiltRing V (j (c.C.definingEquation p))) (UntiltField V (j (c.C.definingEquation p))) (Ideal.Quotient.mk _ (j s)) := by
  let g : c.S →+* UntiltField V (j (c.C.definingEquation p)) :=
    (algebraMap (UntiltRing V (j (c.C.definingEquation p))) (UntiltField V (j (c.C.definingEquation p)))).comp ((Ideal.Quotient.mk _).comp j)
  have hg : ∀ s ∈ Ideal.span {c.C.definingEquation p}, g s = 0 := by
    intro s hs
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    show algebraMap (UntiltRing V (j (c.C.definingEquation p))) (UntiltField V (j (c.C.definingEquation p)))
      (Ideal.Quotient.mk (Ideal.span {j (c.C.definingEquation p)}) (j (x * c.C.definingEquation p))) = 0
    rw [map_mul, map_mul, (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {j (c.C.definingEquation p)})).2 (Ideal.subset_span rfl),
      mul_zero, map_zero]
  let gF : c.S ⧸ Ideal.span {c.C.definingEquation p} →+* UntiltField V (j (c.C.definingEquation p)) := Ideal.Quotient.lift _ g hg
  refine ⟨gF.comp c.fch.ι, fun a s hs => ?_⟩
  show gF (c.fch.ι a) = _
  rw [← hs]
  exact Ideal.Quotient.lift_mk _ _ _

theorem exists_untiltPoint_isChartLift (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K}
    (c : ZariskiChart p π U) (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j' τ')
    (hd : IsDistinguished V (j' (c.C.definingEquation p)))
    (hadm : ∀ i (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι (algebraMap k c.A (t i)) →
      untiltNorm V (j' (c.C.definingEquation p)) (j' s) < 1) :
    ∃ QB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K t, QB.ξ = j' (c.C.definingEquation p) ∧ IsChartLift c (IsScalarTower.toAlgHom k K K) QB j' τ' := by
  have := (hCy _ hd).2.1
  obtain ⟨hnO, -, -, -, -, hOC, -⟩ := hCy _ hd
  obtain ⟨f, hf⟩ := exists_ringHom_subalgebra_untiltField (V := V) c j'
  have hf1 : f 1 = 1 := map_one f
  have hnf : ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      untiltFieldNorm V (j' (c.C.definingEquation p)) (f a) = untiltNorm V (j' (c.C.definingEquation p)) (j' s) := by
    intro a s hs
    rw [hf a s hs, hOC, hnO]
  have hle : ∀ a : c.A, untiltFieldNorm V (j' (c.C.definingEquation p)) (f a) ≤ 1 := by
    intro a
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
    rw [hnf a s hs]
    exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.2.2.1 _
  have hadmf : ∀ i, untiltFieldNorm V (j' (c.C.definingEquation p)) (f (algebraMap k c.A (t i))) < 1 := by
    intro i
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι (algebraMap k c.A (t i)))
    rw [hnf _ s hs]
    exact hadm i s hs
  refine ⟨PointOfEvaluation.pointOfRingHom _ hd f t hadmf (fun c' => hle _), rfl, fun a ha => ?_, hL, fun a s hs => ?_⟩
  · have hx : (IsScalarTower.toAlgHom k K K) a ∈ (PointOfEvaluation.pointOfRingHom _ hd f t hadmf (fun c' => hle _)).R := by
      simp only [IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self, RingHom.id_apply]
      exact AdjoinInverseChart.le_localizationAt _ _ ha
    refine ⟨hx, ?_⟩
    rw [PointOfEvaluation.pointOfRingHom_seminorm_eq_div _ hd f t hadmf _ hx ⟨a, ha⟩ 1 (by rw [hf1]; exact one_ne_zero) (by simp), hf1, div_one]
    exact_mod_cast hle _
  · have hx : (IsScalarTower.toAlgHom k K K) ((a : c.A) : K) ∈ (PointOfEvaluation.pointOfRingHom _ hd f t hadmf (fun c' => hle _)).R := by
      simp only [IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self, RingHom.id_apply]
      exact AdjoinInverseChart.le_localizationAt _ _ a.2
    refine ⟨hx, ?_⟩
    rw [PointOfEvaluation.pointOfRingHom_eval_eq_div _ hd f t hadmf _ hx a 1 (by rw [hf1]; exact one_ne_zero) (by simp), hf1, div_one, hf a s hs]
    rfl
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem isChartLift_of_isChartLift_of_isSeparatedSpace (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K} (hU : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace U)
    (c c₀ : ZariskiChart p π U) (QB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K t) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t) (hξ : QB.ξ = Q.ξ)
    {j' : c.S →+* WittVector p O} {τ' : Fin c.n → O} {j₀ : c₀.S →+* WittVector p O} {τ₀ : Fin c₀.n → O}
    (hc : IsChartLift c (IsScalarTower.toAlgHom k K K) QB j' τ')
    (hc₀ : IsChartLift c₀ (IsScalarTower.toAlgHom k K K) QB j₀ τ₀)
    (hQ₀ : ∀ (a₀ : c₀.A) (s₀ : c₀.S), Ideal.Quotient.mk _ s₀ = c₀.fch.ι a₀ →
      ∃ h : algebraMap K K' ((a₀ : c₀.A) : K) ∈ Q.R,
        Q.η ⟨_, h⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j₀ s₀))) :
    IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ' := by
  rcases QB with ⟨ξB, dB, RB, ηB, kB, aB, bB⟩
  subst hξ
  set QB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K t := ⟨Q.ξ, dB, RB, ηB, kB, aB, bB⟩ with hQB
  have := (hCy Q.ξ Q.dist).2.1
  set ι₀ := IsScalarTower.toAlgHom k K K with hι₀
  have hq := isPrime_centerIdeal hCy QB ι₀ c.A hc.1
  have hq₀ := isPrime_centerIdeal hCy QB ι₀ c₀.A hc₀.1
  have hR : localizationAt c.A (centerIdeal hCy QB ι₀ c.A hc.1) ∈ spec c.A := ⟨_, hq, rfl⟩
  have hR₀ : localizationAt c₀.A (centerIdeal hCy QB ι₀ c₀.A hc₀.1) ∈ spec c₀.A := ⟨_, hq₀, rfl⟩
  have hdom := dominates_localization hCy QB ι₀ c.A hc.1
  have hdom₀ := dominates_localization hCy QB ι₀ c₀.A hc₀.1
  have heq : localizationAt c.A (centerIdeal hCy QB ι₀ c.A hc.1) = localizationAt c₀.A (centerIdeal hCy QB ι₀ c₀.A hc₀.1) :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.eq_of_isSeparatedSpace_of_dominates hU (unitBallSubalgebra hCy QB ι₀) (c.sub hR) (c₀.sub hR₀) hdom hdom₀
  have key : ∀ a : K, a ∈ c.A → ∃ h : algebraMap K K' a ∈ Q.R, ∀ hB : a ∈ QB.R,
      Q.η ⟨_, h⟩ = QB.η ⟨a, hB⟩ := by
    intro a ha
    have ha' : a ∈ localizationAt c₀.A (centerIdeal hCy QB ι₀ c₀.A hc₀.1) := heq ▸ AdjoinInverseChart.le_localizationAt _ _ ha
    obtain ⟨a₁, b₁, hb₁, hab⟩ := (AdjoinInverseChart.mem_localizationAt_iff hq₀).1 ha'
    have hv1 : QB.seminorm (ι₀ (b₁ : K)) = 1 := le_antisymm (hc₀.1 _ b₁.2).2 (not_lt.1 hb₁)
    obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (c₀.fch.ι a₁)
    obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective (c₀.fch.ι b₁)
    obtain ⟨h1, e1⟩ := hQ₀ a₁ s₁ hs₁
    obtain ⟨h2, e2⟩ := hQ₀ b₁ s₂ hs₂
    obtain ⟨g1, f1⟩ := hc₀.2.2 a₁ s₁ hs₁
    obtain ⟨g2, f2⟩ := hc₀.2.2 b₁ s₂ hs₂
    have e1' : Q.η ⟨_, h1⟩ = QB.η ⟨_, g1⟩ := e1.trans f1
    have e2' : Q.η ⟨_, h2⟩ = QB.η ⟨_, g2⟩ := e2.trans f2
    have hne : QB.η ⟨_, g2⟩ ≠ 0 := by
      intro h0
      have hv := seminorm_def QB g2
      rw [h0, ((hCy _ Q.dist).2.2.2.2.1 0).2 rfl, hv1] at hv
      simp at hv
    have hQv : Q.seminorm (algebraMap K K' ((b₁ : c₀.A) : K)) = 1 := by
      rw [seminorm_def Q h2, e2', ← seminorm_def QB g2]; exact hv1
    obtain ⟨hinv, -⟩ := inv_mem_support_and_seminorm_inv_eq_one hCy Q h2 hQv
    have hb0 : ((b₁ : c₀.A) : K) ≠ 0 := by
      intro h0
      apply hne
      have : (⟨_, g2⟩ : QB.R) = 0 := Subtype.ext (by simp [h0])
      rw [this, map_zero]
    have hxa : algebraMap K K' a = algebraMap K K' ((a₁ : c₀.A) : K) * (algebraMap K K' ((b₁ : c₀.A) : K))⁻¹ := by
      rw [hab, map_div₀, div_eq_mul_inv]
    have hmem : algebraMap K K' a ∈ Q.R := hxa ▸ mul_mem h1 hinv
    refine ⟨hmem, fun hB => ?_⟩
    have hQm : Q.η ⟨_, hmem⟩ * Q.η ⟨_, h2⟩ = Q.η ⟨_, h1⟩ := by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      show algebraMap K K' a * algebraMap K K' ((b₁ : c₀.A) : K) = algebraMap K K' ((a₁ : c₀.A) : K)
      rw [hab, ← map_mul, div_mul_cancel₀ _ hb0]
    have hBm : QB.η ⟨a, hB⟩ * QB.η ⟨_, g2⟩ = QB.η ⟨_, g1⟩ := by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      show a * (ι₀ ((b₁ : c₀.A) : K)) = ι₀ ((a₁ : c₀.A) : K)
      simp only [ι₀, IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self, RingHom.id_apply]
      rw [hab, div_mul_cancel₀ _ hb0]
    rw [e2', e1', ← hBm] at hQm
    exact mul_right_cancel₀ hne hQm
  refine ⟨fun a ha => ?_, hc.2.1, fun a s hs => ?_⟩
  · obtain ⟨h, e⟩ := key a ha
    obtain ⟨hB, hle⟩ := hc.1 a ha
    refine ⟨h, ?_⟩
    have hB' : a ∈ QB.R := hB
    have hle' : QB.seminorm a ≤ 1 := hle
    show Q.seminorm (algebraMap K K' a) ≤ 1
    rw [seminorm_def Q h, e hB', ← seminorm_def QB hB']
    exact hle'
  · obtain ⟨h, e⟩ := key _ a.2
    obtain ⟨hB, f⟩ := hc.2.2 a s hs
    exact ⟨h, f.trans (e hB).symm⟩
end

theorem zariskiChartLiftIsClosedMove {k : Type u} [CommRing k] [IsLocalRing k] (hS : TubePointsHaveSetup k) (hEv : ExistsEvalAtPolydiscPoint k) (hPt : PolydiscPointIsClosedMove k)
    (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hGG : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n : ℕ) (S : Type u)
      [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsUniqueFormalExpansionMap p O n S) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.ClosedMoveOfLiftInBall k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb _hbig c P j τ hP hj
    j' τ' hL' hdist hsc hd
  obtain ⟨S⟩ := hS K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hFrobeniusLiftBase
  have hPtF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hFrobeniusLiftBase
  have hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t := fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t
  have hN : 1 ≤ N := hb.1
  have hu : untiltIdealNorm X'.F.X X'.F.π P = ((V.v (∏ i, S.τ i ^ S.c.C.α i) : NNReal) : ℝ) := by
    have e1 := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy S.lift (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    simp only [IsScalarTower.coe_toAlgHom'] at e1
    rw [OpenMoveReflexivity.untiltIdealNorm_boundaryIdeal_eq_seminorm_monomial hBase hPtF hT (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) hCy X' S.c hP
      S.lift]
    rw [show ((∏ i, S.c.xA i ^ S.c.C.α i : S.c.A) : K) = ((boundaryMonomial S.c : S.c.A) : K) from rfl, e1]
    exact congrArg (fun x : NNReal => (x : ℝ))
      (UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C P.dist S.j S.τ (fun i hi => UntiltChartLift.untiltNorm_lift_coord V S.lift.2.1 P.dist i hi))
  have hr : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) = V.v S.ρ := by
    rw [hu, S.ρval, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hr1 : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) < 1 := by
    rw [hr, S.ρval]
    exact pow_lt_one₀ (by positivity) S.lift.2.1.2.2 (by omega)
  have hadmQ : ∀ i (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι (algebraMap k c.A (t₀ i)) →
      untiltNorm V (j' (c.C.definingEquation p)) (j' s) < 1 := by
    intro i s hs
    obtain ⟨h, hη⟩ := hj.2.2 _ s hs
    obtain ⟨hnO, -, -, -, -, hOC, -⟩ := hCy P.ξ P.dist
    have e1 : (⟨_, h⟩ : P.R) = algebraMap k P.R (t₀ i) := Subtype.ext (by
      simp only [IsScalarTower.coe_toAlgHom', Subalgebra.coe_algebraMap]
      exact (IsScalarTower.algebraMap_apply k K K' (t₀ i)).symm)
    rw [e1] at hη
    have hjP : untiltNorm V P.ξ (j s) < 1 := by
      have h2 := P.adm i
      rw [← hη, hOC, hnO] at h2
      exact h2
    obtain ⟨ϖ, hϖ, hnear⟩ := hsc
    exact untiltNorm_lt_one_of_sub_mem_span V P.dist hdist hjP hϖ (hnear s)
  obtain ⟨QB, -, hQB⟩ := exists_untiltPoint_isChartLift hCy c j' τ' hL' hdist hadmQ
  have hPB := RestrictedUntiltPoint.isChartLift_restrictUntiltPoint c hj
  have hIsChartLiftRestrict := RestrictedUntiltPoint.isChartLift_restrictUntiltPoint S.c S.lift
  have hball : InBall (p := p) (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K) (RestrictedUntiltPoint.restrictUntiltPoint (K := K) P) QB
      (Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N)) false :=
    ⟨c, j, j', τ, τ', hPB, hQB, hsc, by rw [if_neg Bool.false_ne_true]; exact hd⟩
  have hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace F₀.X := F₀.var.2
  obtain ⟨j'S, τ'S, hQS, hscS, hdS⟩ := hBR K K p O V hac hCy F₀.π F₀.X hsep _
    S.c (RestrictedUntiltPoint.restrictUntiltPoint (K := K) P) QB S.j S.τ _ false hIsChartLiftRestrict hr1.le (fun _ => hr1) hball
  rw [if_neg Bool.false_ne_true] at hdS
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V S.c.C S.j j'S < 1 := hdS.trans_lt hr1
  obtain ⟨ε, ψ, hε, hspan, hdiff⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V S.c.n S.c.S hac S.c.C S.j j'S S.τ τ'S S.J S.lift.2.1 hQS.2.1 S.isFormalExpansionMap hscS hd1
  obtain ⟨hlψ, hdψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J ε ψ S.lift.2.1 S.isFormalExpansionMap hε
  have hind := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIndependentOfLift V S.c.n S.c.S (hGG p O S.c.n S.c.S) hac S.c.C S.j S.j j'S
    (ψ.toRingHom.comp S.J) S.τ S.τ τ'S S.τ S.lift.2.1 S.lift.2.1 hQS.2.1 hlψ (fun s => by simp) (fun s => by
      have h := neg_mem (hdiff s)
      rw [neg_sub] at h
      exact h) hscS hd1
  have hjQ := UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hQS
  let q : LaurentGaussNorm.PolydiscPoint p O S.c.n l := (ε, ψ, fun _ => 1)
  have hq : InClosedPolydisc V S.ρ q := ⟨hε, by
    show ballRadius V ε ≤ V.v S.ρ
    rw [← hdψ, hind, ← hr]
    exact hdS⟩
  have hspanq : Ideal.span {q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)} = Ideal.span {QB.ξ} := by
    show Ideal.span {ψ (distinguishedPowerSeries (∏ i, S.τ i ^ S.c.C.α i) S.h)} = _
    rw [← S.phi, hspan, hjQ]
  have hmem : q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {QB.ξ} := by
    rw [← hspanq]; exact Ideal.subset_span rfl
  obtain ⟨e, he⟩ := hEv K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S q hε QB.ξ QB.dist hmem
  obtain ⟨Q, hQξ, hMove, hLau, -⟩ :=
    hPt K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S q hq QB.ξ QB.dist hspanq e he
  refine ⟨Q, hMove, isChartLift_of_isChartLift_of_isSeparatedSpace hCy hsep c S.c QB Q hQξ.symm hQB hQS fun a₀ s₀ hs₀ => ?_⟩
  obtain ⟨h, hη⟩ := hLau.2.1 a₀ s₀ hs₀
  refine ⟨h, hη.trans ?_⟩
  congr 1
  apply Ideal.Quotient.eq.mpr
  rw [hQξ, ← hjQ]
  have h2 := neg_mem (hdiff s₀)
  rw [neg_sub] at h2
  exact h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ZariskiChartLift
