import Foliation.AllRanks.Global.Stages.StageSystemAssembly
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse
import Foliation.AllRanks.Resolution.ActionAndReesIdealsTypeZero
import Foliation.AllRanks.Global.InvariantIdeals.SeidenbergBlowupCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution

universe u

section Datum

variable {E : Type u} [Field E] {A : Type u} [CommRing A] {n : ℕ}

theorem TangentStability.not_invariantLexLt_of_invariantLexLe {v w : List ℚ} (h : InvariantLexLe w v) : ¬ InvariantLexLt v w := by
  intro hlt
  rcases h with h | h
  · subst h; exact lt_irrefl _ hlt
  · exact lt_asymm h hlt

theorem mul_notMem_prime {M : Type u} [CommRing M] {P : Ideal M} (hP : P.IsPrime) {a b : M} (ha : a ∉ P)
    (hb : b ∉ P) : a * b ∉ P := fun h => (hP.mem_or_mem h).elim ha hb

theorem lift_preserves_stageIdeal_mod_ker (D : StageDatum E A n) (hD : D.Δ.IsLieDatum) (v : List ℚ)
    (hmax : ∀ q : Ideal D.M, q.IsPrime → RingHom.ker D.π ≤ q → InvariantLexLe (D.Δ.invariantAt q) v)
    (hRker : D.Δ.ideal ≤ RingHom.ker D.π) (Js : ℚ → Ideal D.M)
    (hJs : ∀ P' : Ideal D.M, P'.IsPrime → ¬ (D.Δ.ideal ≤ P' ∧ InvariantLexLt v (D.Δ.invariantAt P')) →
      (D.Δ.ideal ≤ P' ∧ D.Δ.invariantAt P' = v → FiltrationEqAt P' Js (D.Δ.terminalReesAt P')) ∧
      (¬ (D.Δ.ideal ≤ P' ∧ D.Δ.invariantAt P' = v) → FiltrationTrivialAt P' Js))
    (Th : Fin D.Δ.rank → D.M) (hTh : ∀ f ∈ D.Δ.ideal, D.Δ.action Th f ∈ D.Δ.ideal) (e : ℚ) :
    ∀ f ∈ Js e, D.π (D.Δ.action Th f) ∈ D.π '' (Js e : Set D.M) := by
  intro f hf
  set x := D.Δ.action Th f with hx

  let Col : Ideal D.M :=
    { carrier := {w | w * x ∈ Js e}
      add_mem' := by
        intro a b ha hb
        show (a + b) * x ∈ Js e
        rw [add_mul]; exact add_mem ha hb
      zero_mem' := by show (0 : D.M) * x ∈ Js e; rw [zero_mul]; exact zero_mem _
      smul_mem' := by
        intro c a ha
        show (c * a) * x ∈ Js e
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ ha }
  have hCol : ∀ w, w ∈ Col ↔ w * x ∈ Js e := fun w => Iff.rfl

  have hloc : ∀ P' : Ideal D.M, P'.IsPrime → RingHom.ker D.π ≤ P' → ∃ w ∉ P', w * x ∈ Js e := by
    intro P' hP' hker
    have hRP : D.Δ.ideal ≤ P' := hRker.trans hker
    have hnot : ¬ (D.Δ.ideal ≤ P' ∧ InvariantLexLt v (D.Δ.invariantAt P')) := fun h =>
      TangentStability.not_invariantLexLt_of_invariantLexLe (hmax P' hP' hker) h.2
    obtain ⟨hEq, hTriv⟩ := hJs P' hP' hnot
    by_cases hv : D.Δ.invariantAt P' = v
    · obtain ⟨hle1, hle2⟩ := hEq ⟨hRP, hv⟩
      obtain ⟨u1, hu1, h1⟩ := hle1 e f hf
      have h5 := (AnyUniverse.symmetryHasDegreeZero D.Δ P' hD hP' hRP Th hTh).2
      obtain ⟨u2, hu2, h2⟩ := h5 e (u1 * f) h1
      rw [sub_zero] at h2
      have key : u1 * u2 * u1 * x ∈ D.Δ.terminalReesAt P' e := by
        have hexp : u1 * u2 * u1 * x =
            u1 * (u2 * D.Δ.action Th (u1 * f)) - (u2 * D.Δ.action Th u1) * (u1 * f) := by
          rw [TypeZero.act_mul_right, hx]; ring
        rw [hexp]
        exact sub_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1)
      obtain ⟨u3, hu3, h3⟩ := hle2 e _ key
      refine ⟨u3 * (u1 * u2 * u1), ?_, ?_⟩
      · exact mul_notMem_prime hP' hu3 (mul_notMem_prime hP' (mul_notMem_prime hP' hu1 hu2) hu1)
      · have : u3 * (u1 * u2 * u1) * x = u3 * (u1 * u2 * u1 * x) := by ring
        rw [this]; exact h3
    · have ht := hTriv (fun h => hv h.2) e
      obtain ⟨t, htJ, htP⟩ := Set.not_subset.1 ht
      exact ⟨t, htP, Ideal.mul_mem_right _ _ htJ⟩

  have htop : Col ⊔ RingHom.ker D.π = ⊤ := by
    by_contra hne
    obtain ⟨P', hP'max, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨w, hw, hwx⟩ := hloc P' hP'max.isPrime (le_trans le_sup_right hle)
    exact hw (hle (Ideal.mem_sup_left ((hCol w).2 hwx)))
  have h1 : (1 : D.M) ∈ Col ⊔ RingHom.ker D.π := by rw [htop]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
  have hπy : D.π y = 1 := by
    have : y = 1 - z := by rw [← hyz]; ring
    rw [this, map_sub, map_one, RingHom.mem_ker.1 hz, sub_zero]
  refine ⟨y * x, (hCol y).1 hy, ?_⟩
  rw [map_mul, hπy, one_mul]

end Datum

section Span

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_mem_spanIn_of_stable (C : Subalgebra k E) (S : Set E) (θ : Derivation k E E) (hC : ∀ c ∈ C, θ c ∈ C)
    (hS : ∀ s ∈ S, θ s ∈ S) : ∀ x ∈ Desingularization.LogRegularModels.spanIn C S, θ x ∈ Desingularization.LogRegularModels.spanIn C S := by
  intro x hx
  show θ x ∈ Submodule.span C S
  have hx' : x ∈ Submodule.span C S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem s hs => exact Submodule.subset_span (hS s hs)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · have := Submodule.smul_mem (Submodule.span C S) c ha
      rwa [Subalgebra.smul_def] at this
    · have := Submodule.smul_mem (Submodule.span C S) (⟨θ c, hC c c.2⟩ : C) (show a ∈ Submodule.span C S from ‹_›)
      rw [Subalgebra.smul_def] at this
      rw [mul_comm]; exact this

end Span

section Chain

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

open Stages

def HasDerivationLift (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K)
    {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) : Prop :=
  ∀ a, ∀ θ ∈ foliationLogTangent K F X π (CS.chart (sys.pair a)), ∃ Th : Fin (sys.datum a).Δ.rank → (sys.datum a).M,
    (∀ m, (sys.datum a).π ((sys.datum a).Δ.action Th m) = θ ((sys.datum a).π m)) ∧
    (∀ f ∈ (sys.datum a).Δ.ideal, (sys.datum a).Δ.action Th f ∈ (sys.datum a).Δ.ideal)

theorem derivation_mem_adjoin_of_stable (T : Set E) (θ : Derivation k E E) (hT : ∀ t ∈ T, θ t ∈ Algebra.adjoin k T) :
    ∀ x ∈ Algebra.adjoin k T, θ x ∈ Algebra.adjoin k T := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha' hb) (Subalgebra.mul_mem _ hb' ha)

def SeidenbergNormalizationStable : Prop :=
  CharZero k → ∀ {M : Type u} [CommRing M] [IsNoetherianRing M] (p : M →+* E),
    (∀ r : k, algebraMap k E r ∈ Set.range p) → ∀ θ : Derivation k E E, (∀ m, θ (p m) ∈ Set.range p) →
    ∀ x ∈ normE (Algebra.adjoin k (Set.range p)), θ x ∈ normE (Algebra.adjoin k (Set.range p))

theorem derivations_preserve_constructedCharts (hk0 : CharZero k) (hSeid : SeidenbergNormalizationStable (k := k) (E := E))
    {F : Submodule K (Derivation k K K)} {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}
    {Y : Desingularization.LogRegularModels.Model k K} {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    {S : ResolutionSequence k E K} {sys : ℕ → StageSystem K CS n} (hch : IsStageChain K P F X π Y S sys)
    (hpin : ∀ i ≤ S.length, HasDerivationLift K F X π (sys i)) :
    ∀ i ≤ S.length, ∀ a, ∀ θ ∈ foliationLogTangent K F X π (CS.chart ((sys i).pair a)),
      (∀ b ∈ (sys i).chart K a, θ b ∈ (sys i).chart K a) ∧
      (i < S.length → ∀ x ∈ S.center i ((sys i).chart K a), θ x ∈ S.center i ((sys i).chart K a)) := by
  intro i hi a θ hθ
  obtain ⟨Th, hThπ, hThR⟩ := hpin i hi a θ hθ
  have hrange : ∀ m, θ ((sys i).datum a |>.π m) ∈ Set.range ((sys i).datum a).π := fun m =>
    ⟨_, hThπ m⟩
  have hst0 := ((show (sys i).IsStageSystem K P F X π (S.coarseSpace i) from hch.2.2.2.1 i hi).1 a)
  haveI : IsNoetherianRing ((sys i).datum a).M := hst0.1.1
  have hk : ∀ r : k, algebraMap k E r ∈ Set.range ((sys i).datum a).π := by
    intro r
    refine ⟨((sys i).datum a).σ0 (MvPolynomial.C (algebraMap k (CS.admissibleCover ((sys i).pair a)) r)), ?_⟩
    have h := congrArg (fun g => g (MvPolynomial.C (algebraMap k (CS.admissibleCover ((sys i).pair a)) r))) hst0.2.2.2.2.2.1
    simp only [RingHom.comp_apply] at h
    rw [h]
    simp
    rfl
  have hchart : ∀ b ∈ (sys i).chart K a, θ b ∈ (sys i).chart K a := by
    intro b hb
    exact hSeid hk0 ((sys i).datum a).π hk θ hrange b hb
  refine ⟨hchart, fun hil x hx => ?_⟩
  have hsys : (sys i).IsStageSystem K P F X π (S.coarseSpace i) := hch.2.2.2.1 i hi
  obtain ⟨-, -, -, -, -, hsteps⟩ := hch
  obtain ⟨-, -, -, v, hmax, -, hSD⟩ := hsteps i hil
  obtain ⟨-, ⟨w, N, -, -, -, hJ⟩, -⟩ := hSD
  obtain ⟨Js, -, hpinJ, hjeq⟩ := hJ a
  have hst := hsys.1 a
  have hDatum : ((sys i).datum a).Δ.IsLieDatum := hst.1
  have hRker : ((sys i).datum a).Δ.ideal ≤ RingHom.ker ((sys i).datum a).π := hst.2.2.2.2.2.2.1
  rw [hjeq] at hx ⊢
  refine derivation_mem_spanIn_of_stable _ _ θ hchart ?_ x hx
  rintro s ⟨f, hf, rfl⟩
  rw [← hThπ f]
  exact lift_preserves_stageIdeal_mod_ker ((sys i).datum a) hDatum v (fun q hq hker => hmax.2 a q hq hker) hRker Js hpinJ Th hThR (N : ℚ) f hf

end Chain

section P7

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

open Stages

def DerivationsPreserveConstructedCharts (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) {CS : ChartSystem k E K} {n : ℕ} (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n) : Prop :=
  ∀ i ≤ S.length, ∀ a, ∀ θ ∈ foliationLogTangent K F X π (CS.chart ((sys i).pair a)),
    (∀ b ∈ (sys i).chart K a, θ b ∈ (sys i).chart K a) ∧
    (i < S.length → ∀ x ∈ S.center i ((sys i).chart K a), θ x ∈ S.center i ((sys i).chart K a))

def TangentStableUnderLift (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (V Y : Desingularization.LogRegularModels.Model k K)
    (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      (∀ i ≤ S.length, HasDerivationLift K F X π (sys i)) → LogTangentPreservesStages K F X π S

def TangentStableOnEtaleCharts (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (V Y : Desingularization.LogRegularModels.Model k K)
    (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      DerivationsPreserveConstructedCharts K F X π S sys → LogTangentPreservesStages K F X π S

theorem tangentStableUnderLift_of_seidenberg (Good : CoverGoodness k E) (hSeid : SeidenbergNormalizationStable (k := k) (E := E)) (hEt : TangentStableOnEtaleCharts Good) :
    TangentStableUnderLift Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hpin
  exact hEt hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch (derivations_preserve_constructedCharts K hk0 hSeid P hch hpin)

end P7

section Seid

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

open Stages InvariantIdeals

theorem derivation_mem_normE_of_stable [CharZero k] (B : Subalgebra k E) [IsNoetherianRing B] (θ : Derivation k E E)
    (hθ : ∀ b ∈ B, θ b ∈ B) : ∀ y ∈ normE B, θ y ∈ normE B := by
  intro y hy
  change y ∈ normalizationIn B (fractionFieldIn B) at hy
  change θ y ∈ normalizationIn B (fractionFieldIn B)
  letI := InvariantIdeals.algebraOfLe (fractionFieldIn B) B (fun b hb => mem_fractionFieldIn_of_mem B hb)
  haveI := algebraOfLe_isFractionRing (fractionFieldIn B) B (fun b hb => mem_fractionFieldIn_of_mem B hb) exists_div_ne_zero_of_mem_fractionFieldIn
  letI : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  let vL : fractionFieldIn B →ₐ[B] E :=
    { toRingHom := (fractionFieldIn B).val.toRingHom
      commutes' := fun _ => rfl }
  have hvL : Function.Injective vL := Subtype.val_injective
  set yK : fractionFieldIn B := ⟨y, mem_field_of_mem_normalizationIn hy⟩
  have hyK : yK ∈ integralClosure B (fractionFieldIn B) := by
    show IsIntegral B yK
    rw [← isIntegral_algHom_iff vL hvL]
    exact isIntegral_of_mem_normalizationIn hy
  have hD : ∀ b : B, derivationOnFraction B θ hθ (algebraMap B (fractionFieldIn B) b) ∈ (algebraMap B (fractionFieldIn B)).range :=
    fun b => ⟨⟨θ b, hθ b b.2⟩, rfl⟩
  have h := (Algebra.seidenbergDerivationIntegralClosure.{u, u, u}).1 k B (fractionFieldIn B) (derivationOnFraction B θ hθ) hD yK hyK
  have hint : IsIntegral B (vL (derivationOnFraction B θ hθ yK)) := (isIntegral_algHom_iff vL hvL).2 h
  exact Algebra.mem_inf.2 ⟨hint, der_mem_fractionFieldIn B θ hθ (mem_field_of_mem_normalizationIn hy)⟩

theorem seidenbergNormalizationStable : SeidenbergNormalizationStable (k := k) (E := E) := by
  intro hk0 M _ _ p hk θ hθ

  let S' : Subalgebra k E :=
    { carrier := Set.range p
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul p a b⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add p a b⟩
      algebraMap_mem' := hk }
  have hle : Algebra.adjoin k (Set.range p) ≤ S' := Algebra.adjoin_le (fun x hx => hx)
  let f : M →+* Algebra.adjoin k (Set.range p) :=
    p.codRestrict (Algebra.adjoin k (Set.range p)) (fun m => Algebra.subset_adjoin ⟨m, rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨m, hm⟩ := hle hy
    exact ⟨m, Subtype.ext hm⟩
  haveI : IsNoetherianRing (Algebra.adjoin k (Set.range p)) := isNoetherianRing_of_surjective M _ f hf
  exact derivation_mem_normE_of_stable (Algebra.adjoin k (Set.range p)) θ
    (derivation_mem_adjoin_of_stable (Set.range p) θ (fun t ht => Algebra.subset_adjoin (by
      obtain ⟨m, rfl⟩ := ht; exact hθ m)))

theorem tangentStableUnderLift_of_etale (Good : CoverGoodness k E) (hEt : TangentStableOnEtaleCharts Good) : TangentStableUnderLift Good :=
  tangentStableUnderLift_of_seidenberg Good seidenbergNormalizationStable hEt

end Seid

end Foliation.AllRanks.Global.Stages
