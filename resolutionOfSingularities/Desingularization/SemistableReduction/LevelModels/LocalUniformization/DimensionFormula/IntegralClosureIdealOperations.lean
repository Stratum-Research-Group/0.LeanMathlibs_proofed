import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealValuativeCriterion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_of_mem_span_of_subset {R O : Subalgebra vk.integer K} (hRO : R ≤ O) {S : Set K} {P : Submodule O K} (h : S ⊆ P) :
    ∀ x ∈ Submodule.span R S, x ∈ P := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact P.zero_mem
  | add x y _ _ hx hy => exact P.add_mem hx hy
  | smul r x _ hx => exact P.smul_mem (⟨r, hRO r.2⟩ : O) hx

theorem integralClosureIdeal_subset_span {R O : Subalgebra vk.integer K} (hO : IsValuationSubalgebra O) (hRO : R ≤ O) (I : Set K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I := fun _ hf => mem_span_of_mem_integralClosureIdeal hf hO hRO

theorem span_integralClosureIdeal_eq_and_idem (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} {I : Set K} :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I := by
  have h3 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I := fun x hx =>
    (mem_integralClosureIdeal_iff hB).2 fun O hO hRO => mem_of_mem_span_of_subset hRO Submodule.subset_span x hx
  refine ⟨Set.Subset.antisymm (fun x hx => (mem_integralClosureIdeal_iff hB).2 fun O hO hRO =>
      mem_of_mem_span_of_subset hRO (integralClosureIdeal_subset_span hO hRO I) x hx) (fun x hx => Submodule.subset_span hx), ?_, h3, ?_⟩
  · ext f
    rw [mem_integralClosureIdeal_iff hB, mem_integralClosureIdeal_iff hB]
    refine forall_congr' fun O => forall_congr' fun _ => forall_congr' fun hRO => ?_
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    rw [span_span_of_le hRO]
  · ext f
    rw [mem_integralClosureIdeal_iff hB, mem_integralClosureIdeal_iff hB]
    refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun hRO => ?_
    have e : Submodule.span O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Submodule.span O I :=
      le_antisymm (Submodule.span_le.2 (integralClosureIdeal_subset_span hO hRO I))
        (Submodule.span_mono fun x hx => h3 (Submodule.subset_span hx))
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    rw [e]

theorem integralClosureIdeal_mono (hB : SpecLocalizationProperties vk) {R R' : Subalgebra vk.integer K} {I I' : Set K} (hR : R ≤ R') (hI : I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' I') :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' I' := fun f hf => (mem_integralClosureIdeal_iff hB).2 fun O hO hRO =>
  Submodule.span_le.2 (fun x hx => integralClosureIdeal_subset_span hO hRO I' (hI hx)) (mem_span_of_mem_integralClosureIdeal hf hO (hR.trans hRO))

theorem mul_mem_integralClosureIdeal_mul (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} {I J : Set K} {f g : K} (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I)
    (hg : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R J) :
    f * g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) := by
  refine (mem_integralClosureIdeal_iff hB).2 fun O hO hRO => ?_
  have h := Submodule.mul_mem_mul (mem_span_of_mem_integralClosureIdeal hf hO hRO) (mem_span_of_mem_integralClosureIdeal hg hO hRO)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro x ⟨a, ha, b, hb, rfl⟩
  exact Submodule.mul_mem_mul (Submodule.subset_span ha) (Submodule.subset_span hb)

theorem span_span_pow_eq {R O : Subalgebra vk.integer K} (hRO : R ≤ O) (I : Set K) (n : ℕ) :
    Submodule.span O ((Submodule.span R I ^ n : Submodule R K) : Set K) = Submodule.span O I ^ n := by
  rw [Submodule.span_pow, span_span_of_le hRO, Submodule.span_pow]

theorem pow_mem_integralClosureIdeal_pow_iff (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} {I : Set K} {f : K} {n : ℕ} (hn : 0 < n) :
    f ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((Submodule.span R I ^ n : Submodule R K) : Set K) ↔ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I := by
  rw [mem_integralClosureIdeal_iff hB, mem_integralClosureIdeal_iff hB]
  refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun hRO => ?_
  show f ^ n ∈ Submodule.span O _ ↔ f ∈ Submodule.span O I
  rw [span_span_pow_eq hRO]
  refine ⟨fun h => by_contra fun hn' => ?_, fun h => Submodule.pow_mem_pow _ h n⟩
  obtain ⟨f0, hI⟩ := valuation_lt_of_not_mem_span hO hn'
  have := valuation_lt_pow_of_mem_span_pow hO le_rfl f0 hI n hn _ h
  rw [map_pow] at this
  exact lt_irrefl _ this

theorem isValuationSubalgebra_top : IsValuationSubalgebra (⊤ : Subalgebra vk.integer K) := fun _ => Or.inl trivial

theorem integralClosureIdeal_singleton_of_isNormal (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} {g : K} (hR : IsNormal R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {g} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g} := by
  refine Set.Subset.antisymm (fun f hf => ?_) (span_integralClosureIdeal_eq_and_idem hB).2.2.1
  by_cases g0 : g = 0
  · subst g0
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_integralClosureIdeal hf isValuationSubalgebra_top le_top)
    rw [smul_zero] at ha
    subst ha
    exact (Submodule.span R {(0 : K)}).zero_mem
  · have hint : IsIntegral R (f / g) := hB.normal_val.2 fun O hO hRO => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_integralClosureIdeal hf hO hRO)
      rw [← ha, smul_eq_coe_mul, mul_div_cancel_right₀ _ g0]
      exact a.2
    have hfg := hR _ hint
    refine Submodule.mem_span_singleton.2 ⟨⟨f / g, hfg⟩, ?_⟩
    rw [smul_eq_coe_mul]
    exact div_mul_cancel₀ f g0

theorem pow_le_self_of_le_one {R : Subalgebra vk.integer K} {P : Submodule R K} (h : P ≤ 1) :
    ∀ m : ℕ, 1 ≤ m → P ^ m ≤ P := by
  intro m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_succ']
  calc P * P ^ m ≤ P * 1 := mul_le_mul' le_rfl (pow_le_one' h m)
    _ = P := mul_one P

theorem integralClosureIdeal_subset_radical (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} {I : Set K} (hR : IsNormal R) (hI : I ⊆ R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ⊆ radical R I := by
  intro f hf
  have hfR : f ∈ R := hR _ (hB.normal_val.2 fun O hO hRO =>
    Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset (fun x hx => hRO (hI hx)) f (mem_span_of_mem_integralClosureIdeal hf hO hRO))
  refine ⟨hfR, ?_⟩
  obtain ⟨n, c, _, hc, he⟩ := hf
  refine ⟨n, ?_⟩
  have hle : Submodule.span R I ≤ 1 :=
    Submodule.span_le.2 fun x hx => Submodule.mem_one.2 ⟨⟨x, hI hx⟩, rfl⟩
  rw [eq_neg_of_add_eq_zero_left he]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have hc' := pow_le_self_of_le_one hle (n - i) (by omega) (hc (n - i))
  have := Submodule.smul_mem _ (⟨f ^ i, pow_mem hfR i⟩ : R) hc'
  rw [smul_eq_coe_mul, mul_comm] at this
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties

end
