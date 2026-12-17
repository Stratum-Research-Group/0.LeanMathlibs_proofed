import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SpanCoeffs
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R S) :
    r * x ∈ span R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using this

theorem subset_span {R : Subalgebra vk.integer K} {S : Set K} : S ⊆ span R S := fun _ hx => Submodule.subset_span hx

theorem zero_mem_span {R : Subalgebra vk.integer K} {S : Set K} : (0 : K) ∈ span R S := (Submodule.span R S).zero_mem

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_addSubgroup_coe_eq_of_span_eq {R : Subalgebra vk.integer K} {I : Set K} (h : span R I = I) :
    ∃ S : AddSubgroup K, (S : Set K) = I :=
  ⟨(Submodule.span R I).toAddSubgroup,
    (show ((Submodule.span R I).toAddSubgroup : Set K) = span R I from rfl).trans h⟩

theorem exists_addSubgroup_coe_eq_subalgebra (R : Subalgebra vk.integer K) : ∃ S : AddSubgroup K, (S : Set K) = (R : Set K) :=
  ⟨R.toSubring.toAddSubgroup, rfl⟩

theorem exists_algEquiv_map_C_and_hasCoeffsIn_iff (hS : PowerSeriesExtensionProperties vk) {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) (hm : IsDeformationMap τ) :
    ∃ θ : MvPowerSeries σ K ≃ₐ[k] MvPowerSeries σ K, (∀ f, θ (C f) = τ f) ∧
      ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → MapsCoeffsInto τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F := by
  obtain ⟨θ, -, -, hC, -, hK⟩ := hS.til τ hm
  refine ⟨θ, hC, ?_⟩
  rintro I ⟨S, rfl⟩ hI F
  exact hK S hI F

theorem mul_mem_span_of_forall_mul_mem_span {R : Subalgebra vk.integer K} {T S : Set K} {b : K} (_hb : b ∈ R)
    (hT : ∀ t ∈ T, b * t ∈ span R S) : ∀ f ∈ span R T, b * f ∈ span R S := by
  intro f hf
  have hle : Submodule.span R T ≤ (Submodule.span R S).comap (LinearMap.mulLeft R b) := by
    rw [Submodule.span_le]
    intro t ht
    exact hT t ht
  exact hle hf

theorem exists_isUnitIn_mul_mem_span_of_subset_span (hB : SpecLocalizationProperties vk) {z ξ : Subalgebra vk.integer K} {S I : Set K} (hξ : ξ ∈ spec z)
    (hzn : ∃ T' : Set K, T'.Finite ∧ span z T' = span z I)
    (hI : I ⊆ z) (hIs : span z I = I) (hsub : I ⊆ span ξ S) :
    ∃ b ∈ z, IsUnitIn ξ b ∧ ∀ f ∈ I, b * f ∈ span z S := by
  classical
  have hloc : IsLocalizationOf z ξ := (hB.spec_iff.mp hξ).2
  obtain ⟨T, hTSubsetIdeal, hTf, hTs⟩ := hB.fin_span hzn hI
  have key : ∀ T' : Finset K, (T' : Set K) ⊆ I → ∃ b ∈ z, IsUnitIn ξ b ∧ ∀ t ∈ T', b * t ∈ span z S := by
    intro T'
    refine Finset.induction_on T' ?_ ?_
    · intro _
      exact ⟨1, z.one_mem, isUnitIn_one ξ, fun t ht => absurd ht (Finset.notMem_empty t)⟩
    · intro a s _ ih hsub'
      obtain ⟨b, hbz, hbU, hb⟩ := ih (fun x hx => hsub' (by simp [hx]))
      have haI : a ∈ I := hsub' (by simp)
      obtain ⟨c, hcz, hcU, hc⟩ := (hB.span_loc hloc).mp (hsub haI)
      refine ⟨c * b, z.mul_mem hcz hbz, isUnitIn_mul hcU hbU, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · rw [mul_comm c b, mul_assoc]
        exact mul_mem_span hbz hc
      · rw [mul_assoc]
        exact mul_mem_span hcz (hb t ht')
  obtain ⟨b, hbz, hbU, hb⟩ := key hTf.toFinset (by rw [Set.Finite.coe_toFinset]; exact hTSubsetIdeal)
  refine ⟨b, hbz, hbU, ?_⟩
  have := mul_mem_span_of_forall_mul_mem_span (R := z) (T := T) (S := S) hbz (fun t ht => hb t (hTf.mem_toFinset.mpr ht))
  intro f hf
  apply this
  rw [hTs, hIs]
  exact hf

theorem exists_eq_sum_C_mul_of_hasCoeffsIn_span {σ : Type} {R : Subalgebra vk.integer K} (T : Finset K) (P : MvPowerSeries σ K)
    (hP : HasCoeffsIn (span R (T : Set K)) P) :
    ∃ G : K → MvPowerSeries σ K, (∀ t, HasCoeffsIn (R : Set K) (G t)) ∧ P = ∑ t ∈ T, C t * G t := by
  have h : ∀ d, ∃ c : K → R, ∑ t ∈ T, c t • t = coeff d P := fun d => by
    have := hP d
    simp only [span, SetLike.mem_coe] at this
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp this
    exact ⟨c, hc⟩
  choose c hc using h
  obtain ⟨G, hG⟩ : ∃ G : K → MvPowerSeries σ K, ∀ t d, coeff d (G t) = (c d t : K) :=
    ⟨fun t d => (c d t : K), fun t d => rfl⟩
  refine ⟨G, fun t d => by rw [hG]; exact (c d t).2, ?_⟩
  ext d
  rw [map_sum, ← hc d]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_C_mul, hG, Subalgebra.smul_def, smul_eq_mul, mul_comm]

theorem hasCoeffsIn_span_mul {σ : Type} {R : Subalgebra vk.integer K} {S : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (span R S) F) (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (span R S) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  show _ ∈ Submodule.span R S
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [mul_comm]
  exact mul_mem_span (hG e.2) (hF e.1)

theorem hasCoeffsIn_span_sum {σ : Type} {R : Subalgebra vk.integer K} {S : Set K} (T : Finset K) (P : K → MvPowerSeries σ K)
    (hP : ∀ t ∈ T, HasCoeffsIn (span R S) (P t)) : HasCoeffsIn (span R S) (∑ t ∈ T, P t) := by
  intro d
  rw [map_sum]
  show _ ∈ Submodule.span R S
  exact Submodule.sum_mem _ fun t ht => hP t ht d

theorem hasCoeffsIn_C_of_span_eq {σ : Type} {R : Subalgebra vk.integer K} {I : Set K} {f : K} (hIs : span R I = I) (hf : f ∈ I) :
    HasCoeffsIn I (C f : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hf
  · rw [← hIs]
    exact zero_mem_span

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SpanCoeffs
