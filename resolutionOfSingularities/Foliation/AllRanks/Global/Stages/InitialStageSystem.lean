import Foliation.AllRanks.Global.Stages.NormalizationInside
import Foliation.AllRanks.Global.Stages.StageDatumRestriction

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def initialStageSystem {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) : StageSystem K CS n where
  ι := CS.ι
  fin := CS.fin
  pair := id
  datum := fun c => (letI := algebraOfLe (P.base_le c); initialStage (P.structConst c) (P.polyAction c) (P.generators c) (CS.chart c).val.toRingHom :
        StageDatum E (CS.admissibleCover c) n)

theorem range_initialStageSystem {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (c : CS.ι)
    (hgen : letI := algebraOfLe (P.base_le c); Algebra.adjoin (CS.admissibleCover c) (Set.range (P.generators c)) = ⊤) :
    Set.range ((initialStageSystem K P).datum c).π = (CS.chart c : Set E) := by
  letI := algebraOfLe (P.base_le c)
  show Set.range ((CS.chart c).val.toRingHom.comp (MvPolynomial.aeval (R := CS.admissibleCover c) (P.generators c)).toRingHom) = _
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    exact ((MvPolynomial.aeval (R := CS.admissibleCover c) (P.generators c)) m).2
  · intro hx
    have hmem : (⟨x, hx⟩ : CS.chart c) ∈ (MvPolynomial.aeval (R := CS.admissibleCover c) (P.generators c)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hgen]; trivial
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, by
      show ((MvPolynomial.aeval (R := CS.admissibleCover c) (P.generators c)) m : E) = x
      have hm' : (MvPolynomial.aeval (R := CS.admissibleCover c) (P.generators c)) m = ⟨x, hx⟩ := hm
      rw [hm']⟩

theorem chart_initialStageSystem {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (c : CS.ι)
    (hgen : letI := algebraOfLe (P.base_le c); Algebra.adjoin (CS.admissibleCover c) (Set.range (P.generators c)) = ⊤)
    (hN : IsNormalDomE (CS.chart c)) : (initialStageSystem K P).chart K c = CS.chart c := by
  unfold StageSystem.chart
  rw [range_initialStageSystem K P c hgen, Algebra.adjoin_eq, normE_eq_self hN]

theorem charts_initialStageSystem {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (h : ∀ c, (initialStageSystem K P).chart K c = CS.chart c) : (initialStageSystem K P).charts K = CS.toChartFamily := by
  have h' : (initialStageSystem K P).chart K = CS.chart := funext h
  unfold StageSystem.charts
  rw [h']
  rfl

theorem idealSet_comap_inclusion {A B : Subalgebra k E} (h : A ≤ B) (Q : Ideal B) :
    idealSet (Q.comap (Subalgebra.inclusion h).toRingHom) = idealSet Q ∩ (A : Set E) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨Subalgebra.inclusion h y, hy, rfl⟩, y.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    exact ⟨⟨y, hx⟩, by
      show Subalgebra.inclusion h ⟨y, hx⟩ ∈ Q
      have he : Subalgebra.inclusion h ⟨y, hx⟩ = y := Subtype.ext rfl
      rw [he]; exact hy, rfl⟩

def CoveredPairChartEtaleOffZ (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS →
    ∀ c (Q : Ideal (CS.chart c)), Q.IsPrime → PrimeOffZ K X π (CS.chart c) Q → EtaleOverCoarseAt K Y (CS.chart c) (idealSet Q)

def InitialStageEtalePrimeFinished (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ c (q : Ideal ((initialStageSystem K P).datum c).M), q.IsPrime → RingHom.ker ((initialStageSystem K P).datum c).π ≤ q →
    (∃ Q0 : Ideal (CS.chart c), Q0.IsPrime ∧ IsEtaleOverAt (CS.admissibleCover c) (CS.chart c) (idealSet Q0) ∧
      letI := algebraOfLe (P.base_le c);
      ∀ f : MvPolynomial (Fin n) (CS.admissibleCover c),
        ((initialStageSystem K P).datum c).σ0 f ∈ q ↔ ((MvPolynomial.aeval (P.generators c) f : CS.chart c) : E) ∈ idealSet Q0) →
    IsFinishedValue n (((initialStageSystem K P).datum c).Δ.invariantAt q)

theorem coe_mem_idealSet_iff {B : Subalgebra k E} (Q : Ideal B) (x : B) : (x : E) ∈ idealSet Q ↔ x ∈ Q := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [← Subtype.ext hxy]; exact hy
  · intro h; exact ⟨x, h, rfl⟩

def InitialStageZigzagOverFibreJoin (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ c c' (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)), P''.IsPrime →
    ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', ∃ hQ : Q''.IsPrime,
      fibreProductNormalization K (CS.chart c) (CS.chart c') σ ≤ B'' ∧ IsNormalDomE B'' ∧
      idealSet Q'' ∩ (fibreProductNormalization K (CS.chart c) (CS.chart c') σ : Set E) = idealSet P'' ∧
      IsEtaleOverAt (CS.chart c) B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (CS.chart c')) B'' (idealSet Q'') ∧
      ∃ (h : ∀ m, (RingHom.id E) (((initialStageSystem K P).datum c).π m) ∈ B'')
        (h' : ∀ m, (σ.toAlgHom.toRingHom) (((initialStageSystem K P).datum c').π m) ∈ B''),
        letI := hQ; MoveZigzag ((initialStageSystem K P).pointedDatum K c (RingHom.id E) B'' h Q'') ((initialStageSystem K P).pointedDatum K c' σ.toAlgHom.toRingHom B'' h' Q'')

def InitialStageDerivationsLift (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (c : CS.ι), ∀ θ ∈ foliationLogTangent K F X π (CS.chart c), ∃ Th : Fin ((initialStageSystem K P).datum c).Δ.rank → ((initialStageSystem K P).datum c).M,
      (∀ m, ((initialStageSystem K P).datum c).π (((initialStageSystem K P).datum c).Δ.action Th m) = θ (((initialStageSystem K P).datum c).π m)) ∧
      ∀ f ∈ ((initialStageSystem K P).datum c).Δ.ideal, ((initialStageSystem K P).datum c).Δ.action Th f ∈ ((initialStageSystem K P).datum c).Δ.ideal

def InitialStageLiftsAtDivisorialValuations (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (c : CS.ι) (K' : IntermediateField k E) (s : Finset E), (∀ x ∈ s, IsAlgebraic (InvariantIdeals.fractionFieldIn (CS.chart c)) x) →
      K' = IntermediateField.adjoin k ((InvariantIdeals.fractionFieldIn (CS.chart c) : Set E) ∪ (s : Set E)) →
      ∀ μ : AddValuation K' (WithTop ℤ),
        InvariantIdeals.IsDivisorialCenteredOver K' (CS.chart c) (idealOnChart K X π (CS.chart c)) μ →
        ∀ θ ∈ InvariantIdeals.foliationValuationLattice K F K' μ, ∃ (L : ℕ) (Yl : Fin L → Fin ((initialStageSystem K P).datum c).Δ.rank → ((initialStageSystem K P).datum c).M)
          (cl : Fin L → E), (∀ l, cl l ∈ InvariantIdeals.valuationRingIn K' μ) ∧
          ∀ m, θ (((initialStageSystem K P).datum c).π m) = ∑ l, cl l * ((initialStageSystem K P).datum c).π (((initialStageSystem K P).datum c).Δ.action (Yl l) m)

theorem initialStageSystemExists_of_initialStageIsStage (Good : CoverGoodness k E) (h0 : InitialStageIsStage.{u, u}) (hEt : CoveredPairChartEtaleOffZ Good) (hZ : InitialStageZigzagOverFibreJoin Good)
    (hFin : InitialStageEtalePrimeFinished Good) (hPin : InitialStageDerivationsLift Good) (hPg : InitialStageLiftsAtDivisorialValuations Good) : InitialStageSystemExists Good := by
  intro hk hc hE K halg F X π V Y CS hcov ρ n P hP
  have hcp := hcov.2.2.2.2.2.2.2.2.1
  have hcovY := hcov.2.2.2.2.2.2.2.2.2.1
  have H4 := hcov.2.2.2.2.2.2.2.2.2.2.1
  have H3 := hcov.2.2.2.2.2.2.2.2.2.2.2.1
  have HZ := hcov.2.2.2.2.2.2.2.2.2.2.2.2
  have hch : ∀ c, (initialStageSystem K P).chart K c = CS.chart c := fun c =>
    chart_initialStageSystem K P c (by letI := algebraOfLe (P.base_le c); exact (hP c).1.adjoin_eq_top) (hcp c).2.2.2.2.2.2.1
  refine ⟨initialStageSystem K P, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hch, fun c => ⟨c, rfl⟩⟩
  · intro c
    letI := algebraOfLe (P.base_le c)
    exact h0 (P.δ c) (P.structConst c) (P.logIdeal c) (P.generators c) (CS.chart c).val.toRingHom (hP c).1
      (fun x y h => Subtype.ext h) (P.polyAction c) (hP c).2.1
  · rw [charts_initialStageSystem K P hch]; exact hcovY
  · intro c
    rw [hch c]
    exact hEt hk hc hE K halg F X π V Y CS hcov c
  · intro a a'
    rw [hch a, hch a']
    intro Q Q' hQ hQ' R hR hl hl'
    obtain ⟨σ, A'', B'', Q'', hQ'', -, -, -, hBB, hσB, -, hN, h1, h2, -⟩ := H3 a a' Q Q' hQ hQ' R hR hl hl'
    have hC : Algebra.adjoin k ((CS.chart a : Set E) ∪ autImage K σ (CS.chart a')) ≤ B'' :=
      Algebra.adjoin_le (Set.union_subset hBB hσB)
    have hle : fibreProductNormalization K (CS.chart a) (CS.chart a') σ ≤ B'' := normE_le_of_isNormalDomE hC hN
    have hBf : ((CS.chart a : Subalgebra k E) : Set E) ⊆ (fibreProductNormalization K (CS.chart a) (CS.chart a') σ : Set E) :=
      fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
    have hσf : ((autImage K σ (CS.chart a') : Subalgebra k E) : Set E) ⊆ (fibreProductNormalization K (CS.chart a) (CS.chart a') σ : Set E) :=
      fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inr hx))
    haveI := hQ''
    refine ⟨σ, Q''.comap (Subalgebra.inclusion hle).toRingHom, inferInstance, ?_, ?_⟩
    · rw [idealSet_comap_inclusion, Set.inter_assoc, Set.inter_eq_right.mpr hBf]; exact h1
    · rw [idealSet_comap_inclusion, Set.inter_assoc, Set.inter_eq_right.mpr hσf]; exact h2
  · intro a a'
    rw [hch a, hch a']
    intro σ P'' hP''
    obtain ⟨e1, e2⟩ := (H4 a a' σ).1 P'' hP''
    exact ⟨e1, e2, hZ hk hc hE K halg F X π V Y CS hcov P hP a a' σ P'' hP''⟩
  · intro a
    rw [hch a]
    exact HZ a
  · intro (a : CS.ι)
    rw [hch a]
    intro Q hQ hoff q hq
    letI := algebraOfLe (P.base_le a)
    have hq' : q = Ideal.comap (MvPolynomial.aeval (R := CS.admissibleCover a) (P.generators a)).toRingHom Q := by
      ext m
      rw [hq m]
      exact coe_mem_idealSet_iff Q _
    have hqp : q.IsPrime := by
      haveI := hQ
      rw [hq']
      exact Ideal.comap_isPrime _ _
    have hker : RingHom.ker ((initialStageSystem K P).datum a).π ≤ q := by
      intro m hm
      rw [hq m, RingHom.mem_ker.mp hm]
      exact ⟨0, Q.zero_mem, rfl⟩
    exact hFin hk hc hE K halg F X π V Y CS hcov P hP a q hqp hker
      ⟨Q, hQ, (hcp a).2.2.2.2.2.2.2 Q hQ hoff, fun f => hq f⟩
  · exact fun (a : CS.ι) => hFin hk hc hE K halg F X π V Y CS hcov P hP a
  · exact fun (a : CS.ι) => hPin hk hc hE K halg F X π V Y CS hcov P hP a
  · intro (a : CS.ι)
    rw [hch a]
    exact hPg hk hc hE K halg F X π V Y CS hcov P hP a

theorem initialStageSystemExists_of_coveredPairChartEtaleOffZ (Good : CoverGoodness k E) (hEt : CoveredPairChartEtaleOffZ Good) (hZ : InitialStageZigzagOverFibreJoin Good) (hFin : InitialStageEtalePrimeFinished Good)
    (hPin : InitialStageDerivationsLift Good) (hPg : InitialStageLiftsAtDivisorialValuations Good) : InitialStageSystemExists Good :=
  initialStageSystemExists_of_initialStageIsStage Good initialStageIsStage hEt hZ hFin hPin hPg

end Foliation.AllRanks.Global.Stages
