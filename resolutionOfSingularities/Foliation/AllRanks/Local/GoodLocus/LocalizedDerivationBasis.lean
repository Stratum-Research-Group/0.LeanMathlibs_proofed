import Mathlib
import Foliation.AllRanks.Local.GoodLocus.CohenChartAndIzumiInputs
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing

section Loc

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B] (p : Ideal B) [p.IsPrime]

theorem leibnizMaps_eq_of_localization_field {S F : Type*} [CommRing S] [Algebra B S] (M : Submonoid B) [IsLocalization M S] [Field F]
    (h : S →+* F) (hM : ∀ s ∈ M, h (algebraMap B S s) ≠ 0) (D1 D2 : S → F)
    (h1 : ∀ a b, D1 (a * b) = h a * D1 b + h b * D1 a) (h2 : ∀ a b, D2 (a * b) = h a * D2 b + h b * D2 a)
    (hB : ∀ b, D1 (algebraMap B S b) = D2 (algebraMap B S b)) : D1 = D2 := by
  funext z
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  have e : IsLocalization.mk' S b s * algebraMap B S s = algebraMap B S b := IsLocalization.mk'_spec S b s
  have k1 := h1 (IsLocalization.mk' S b s) (algebraMap B S s)
  have k2 := h2 (IsLocalization.mk' S b s) (algebraMap B S s)
  rw [e] at k1 k2
  have hs := hM s s.2
  apply mul_left_cancel₀ hs
  linear_combination -k1 + k2 + hB b - h (IsLocalization.mk' S b s) * hB s

theorem derivation_localization_ext (D1 D2 : Derivation k (Localization.AtPrime p) (Localization.AtPrime p))
    (h : ∀ b, D1 (algebraMap B (Localization.AtPrime p) b) = D2 (algebraMap B (Localization.AtPrime p) b)) :
    D1 = D2 := by
  ext z
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  have e := IsLocalization.mk'_spec (Localization.AtPrime p) b s
  have k1 := D1.leibniz (IsLocalization.mk' (Localization.AtPrime p) b s) (algebraMap B _ s)
  have k2 := D2.leibniz (IsLocalization.mk' (Localization.AtPrime p) b s) (algebraMap B _ s)
  rw [e, smul_eq_mul, smul_eq_mul] at k1 k2
  have hu := IsLocalization.map_units (Localization.AtPrime p) s
  apply hu.mul_left_cancel
  linear_combination -k1 + k2 + h b - IsLocalization.mk' (Localization.AtPrime p) b s * h s

noncomputable def localizeDerivation (D : Derivation k B B) : Derivation k (Localization.AtPrime p) (Localization.AtPrime p) :=
  D.localizationMap p.primeCompl

theorem localizeDerivation_algebraMap (D : Derivation k B B) (b : B) :
    localizeDerivation p D (algebraMap B (Localization.AtPrime p) b) = algebraMap B (Localization.AtPrime p) (D b) :=
  Derivation.localizationMap_algebraMap D p.primeCompl b

variable {TT : Submodule B (Derivation k B B)} {ι : Type*} [Fintype ι] (δ : Module.Basis ι B TT)

theorem eq_sum_basis_repr_smul (θ : Derivation k B B) (hθ : θ ∈ TT) :
    θ = ∑ j, δ.repr ⟨θ, hθ⟩ j • (δ j : Derivation k B B) := by
  have := congrArg Subtype.val (δ.sum_repr ⟨θ, hθ⟩)
  rw [Submodule.coe_sum] at this
  simpa using this.symm

theorem localizeDerivation_eq_sum_of_eq_sum (θ : Derivation k B B) (r : ι → B) (hθ : θ = ∑ j, r j • (δ j : Derivation k B B))
    (θ' : Derivation k (Localization.AtPrime p) (Localization.AtPrime p))
    (hθ' : ∀ b, θ' (algebraMap B _ b) = algebraMap B _ (θ b)) :
    θ' = ∑ j, algebraMap B (Localization.AtPrime p) (r j) • localizeDerivation p (δ j : Derivation k B B) := by
  refine derivation_localization_ext p _ _ fun b => ?_
  rw [hθ', hθ, CodimOne.PowerSeries.derivation_sum_apply, CodimOne.PowerSeries.derivation_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.smul_apply, Derivation.smul_apply, localizeDerivation_algebraMap, smul_eq_mul, smul_eq_mul, map_mul]

theorem localizeDerivationModule_eq_span_localizeDerivation : Statement.localizeDerivationModule TT p = Submodule.span (Localization.AtPrime p)
    (Set.range fun j => localizeDerivation p (δ j : Derivation k B B)) := by
  apply le_antisymm
  · unfold Statement.localizeDerivationModule
    rw [Submodule.span_le]
    rintro θ' ⟨θ, hθ, hext⟩
    rw [localizeDerivation_eq_sum_of_eq_sum p δ θ _ (eq_sum_basis_repr_smul δ θ hθ) θ' hext]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(δ j : Derivation k B B), (δ j).2, fun b => localizeDerivation_algebraMap p _ b⟩

theorem linearIndependent_localizeDerivation : LinearIndependent (Localization.AtPrime p) (fun j => localizeDerivation p (δ j : Derivation k B B)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples p.primeCompl (Finset.univ : Finset ι) g
  choose a ha using fun i => hs i (Finset.mem_univ i)

  have hinj : Function.Injective (algebraMap B (Localization.AtPrime p)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors p)
  have hsum : ∑ i, a i • (δ i : Derivation k B B) = 0 := by
    ext b
    apply hinj
    have e : algebraMap B (Localization.AtPrime p) s *
        ∑ i, g i * algebraMap B (Localization.AtPrime p) ((δ i : Derivation k B B) b) = 0 := by
      have := congrArg (fun D => D (algebraMap B (Localization.AtPrime p) b)) hg
      simp only [CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, localizeDerivation_algebraMap, smul_eq_mul,
        Derivation.zero_apply] at this
      rw [this, mul_zero]
    rw [Derivation.zero_apply, map_zero, CodimOne.PowerSeries.derivation_sum_apply, map_sum, ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, ha i, Algebra.smul_def]
    ring
  have hsum' : ∑ i, a i • δ i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa using hsum
  have ha0 := Fintype.linearIndependent_iff.1 δ.linearIndependent a hsum' j
  have e := ha j
  rw [ha0, map_zero, Algebra.smul_def] at e
  exact ((IsLocalization.map_units (Localization.AtPrime p) s).mul_right_eq_zero).1 e.symm

theorem lie_localizeDerivation_mem_span (hinv : IsInvolutive TT) (i j : ι) : ∃ c : ι → Localization.AtPrime p,
    ⁅localizeDerivation p (δ i : Derivation k B B), localizeDerivation p (δ j : Derivation k B B)⁆ =
      ∑ l, c l • localizeDerivation p (δ l : Derivation k B B) := by
  have hm : ⁅(δ i : Derivation k B B), (δ j : Derivation k B B)⁆ ∈ TT := hinv _ (δ i).2 _ (δ j).2
  refine ⟨fun l => algebraMap B _ (δ.repr ⟨_, hm⟩ l), localizeDerivation_eq_sum_of_eq_sum p δ _ _ (eq_sum_basis_repr_smul δ _ hm) _ fun b => ?_⟩
  rw [Derivation.commutator_apply, Derivation.commutator_apply, localizeDerivation_algebraMap, localizeDerivation_algebraMap, localizeDerivation_algebraMap, localizeDerivation_algebraMap,
    map_sub]

end Loc

end Foliation.AllRanks.Local.GoodLocus
