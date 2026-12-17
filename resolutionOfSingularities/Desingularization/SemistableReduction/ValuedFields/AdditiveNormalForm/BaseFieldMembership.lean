import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.PullbackProperties
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder

section
variable {n : ℕ} {E : Type u} [Field E] (K : Subfield E)

def MemBaseField (f : MvPowerSeries (Fin n) E) : Prop := ∀ I, coeff I f ∈ K

lemma add_mem {f g : MvPowerSeries (Fin n) E} (hf : MemBaseField K f) (hg : MemBaseField K g) : MemBaseField K (f + g) :=
  fun I => by
    rw [map_add]
    exact K.add_mem (hf I) (hg I)

lemma mul_mem {f g : MvPowerSeries (Fin n) E} (hf : MemBaseField K f) (hg : MemBaseField K g) : MemBaseField K (f * g) :=
  fun I => by
    classical
    rw [coeff_mul]
    exact K.sum_mem fun x _ => K.mul_mem (hf _) (hg _)

lemma C_mem {c : E} (hc : c ∈ K) : MemBaseField K (C c : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_C]
  split_ifs
  exacts [hc, K.zero_mem]

lemma one_mem : MemBaseField K (1 : MvPowerSeries (Fin n) E) := by
  simpa using C_mem K (n := n) K.one_mem

lemma X_mem (m : Fin n) : MemBaseField K (X m : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

lemma pow_mem {f : MvPowerSeries (Fin n) E} (hf : MemBaseField K f) (k : ℕ) : MemBaseField K (f ^ k) := by
  induction k with
  | zero => simpa using one_mem K
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem K ih hf

lemma prod_mem {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (hf : ∀ i ∈ s, MemBaseField K (f i)) : MemBaseField K (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem K
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem K (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sum_mem {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (hf : ∀ i ∈ s, MemBaseField K (f i)) : MemBaseField K (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]
  exact K.sum_mem fun i hi => hf i hi I

end

variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

lemma image_mem (hu : IsOrthogonalBasis p z) (K : Subfield E) (hzK : ∀ s, z s ∈ K)
    (hK : ∀ x ∈ K, ∃ a : (Fin n → Fin p) → E, (∀ I, a I ∈ K) ∧
      x = ∑ I, (∏ s, z s ^ (I s : ℕ)) * a I ^ p) :
    ∀ N, ∀ x ∈ K, MemBaseField K (truncatedSeries hu N x) := by
  intro N
  induction N with
  | zero =>
    intro x hx
    rw [apply_zero]
    exact C_mem K hx
  | succ N ih =>
    intro x hx
    obtain ⟨a, haK, ha⟩ := hK x hx
    have hex : exponent hu x = a := expansion_unique hu a ha
    rw [apply_succ, hex]
    refine sum_mem K _ fun I _ => mul_mem K ?_ (pow_mem K (ih _ (haK I)) _)
    exact prod_mem K _ fun m _ => pow_mem K (add_mem K (C_mem K (hzK m)) (X_mem K m)) _

theorem norm_taylor_le : taylorPullback.{u} p := by
  intro E _ _ _ n z hu
  refine ⟨taylor hu, constantCoeff_taylor hu, taylor_zero hu, taylor_bound hu, ?_⟩
  intro K hzK hK x hx I Ω _ ι₁ ι₂ hι
  apply hι
  rw [taylor_apply, coeff_apply]
  exact image_mem hu K hzK hK _ x hx I

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound
